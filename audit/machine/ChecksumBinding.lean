import ChecksumImage
import ChecksumTable
set_option maxRecDepth 16384
namespace ChecksumTable
theorem validated : Checksum.linked ChecksumImage.bytes ChecksumImage.chunks = some code := by rfl
end ChecksumTable
