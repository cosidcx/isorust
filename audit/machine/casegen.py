"""Emit small proof obligations from untrusted state and radix-sort proposals."""
import json
from pathlib import Path


def literal(xs):
    return '[' + ','.join(map(str, xs)) + ']'


def generate(folder, start, stop, skip):
    group = f'Group{start}'
    rows = json.loads((folder / f'{group}.json').read_text())
    options = ['open Checksum ChecksumTable', 'set_option maxRecDepth 16384',
               'set_option maxHeartbeats 3000000', 'set_option Elab.async false']
    walk = [f'import {group}Data', f'namespace {group}', *options]
    forms = walk.copy()
    final = [f'import {group}Walk', f'import {group}Forms', f'namespace {group}', *options]
    for n, (points, ids) in rows:
        terminal = points[-1][1]
        result = f'some (.ready {terminal})'
        args = f'code {skip} {stop} {n}'
        prev, state, path = 0, '{}', []
        for count, new in points:
            rest, k = 160-count, count-prev
            edge = f'edge{n}_{count}'
            walk.append(f'private theorem {edge} : advance {args} {k} {state} = some {new} := by rfl')
            path.append(f'    _ = run {args} {rest} {new} := run_advance (t:=code) (skip:={skip}) '
                        f'(stop:={stop}) (n:={n}) (s:={state}) (u:={new}) (k:={k}) {rest} {edge}')
            prev, state = count, new
        walk.extend([f'theorem path{n} : run {args} 160 {{}} = {result} := by', '  calc',
                     *path, f'    _ = {result} := by rfl'])
        forms.extend([f'def ids{n} : List Nat := {literal(ids)}',
                      f'theorem form{n} : (lane {terminal}.di 3).form = some ⟨0,ids{n}⟩ := by rfl'])
        perm = ids
        for j, bit in enumerate((1, 2, 4, 8, 16, 32, 64, 128)):
            new = [i for i in perm if i & bit == 0] + [i for i in perm if i & bit != 0]
            a = f'ids{n}' if j == 0 else f'd{n}_{j}'
            b = f'd{n}_{j+1}'
            forms.append(f'def {b} : List Nat := ' + (a if new == perm else literal(new)))
            forms.append(f'theorem pass{n}_{j} : {a}.filter (fun i => i &&& {bit} == 0) ++ '
                         f'{a}.filter (fun i => !(i &&& {bit} == 0)) = {b} := by rfl')
            perm = new
        final.extend([f'private theorem high{n} : checkByte (lane {terminal}.di 3) (List.range {n}) = true := by',
                      f'  rw [checkByte,form{n}]',
                      '  simp only [order, ' + ','.join(f'pass{n}_{j}' for j in range(8)) + ']',
                      '  decide +kernel', f'theorem case{n} : checked {args} = true := by',
                      f'  rw [checked,path{n}]',
                      f'  change (_ && checkByte (lane {terminal}.di 3) (List.range {n})) = true',
                      f'  rw [high{n}]', '  decide +kernel'])
    for suffix, lines in [('Walk', walk), ('Forms', forms), ('', final)]:
        (folder / f'{group}{suffix}.lean').write_text('\n'.join([*lines, f'end {group}']) + '\n')
