#!/usr/bin/env bash
# Restore only external dependencies. Run in the root of a Linux checkout.
set -euo pipefail
node scripts/build.mjs --check
lean --version
lake --version
node scripts/packages.mjs
mapfile -t roots < scripts/mathlib.txt
lake exe cache get "${roots[@]}"
node scripts/build.mjs --check

dg=.lake/packages/DifferentialGeometry
parts=$(mktemp -d)
echo "Using temporary storage at $parts"
base=https://github.com/qinz1yang/differential-geometry/releases/download/v1.0.0
# Only remove files created in the temporary directory allocated above.
cleanup() {
  for f in "$parts"/differential-geometry-v1.0.0-build.tar.zst.part0[0-3] "$parts/list"; do
    if [[ -f "$f" ]]; then unlink "$f"; fi
  done
  rmdir "$parts"
}
trap cleanup EXIT
archives=()
for part in 00 01 02 03; do
  name="differential-geometry-v1.0.0-build.tar.zst.part$part"
  curl --fail --location --silent --show-error --retry 5 --retry-all-errors \
    --output "$parts/$name" "$base/$name"
  archives+=("$parts/$name")
done
(cd "$parts" && sha256sum --check --strict -) < scripts/dg.sha256
# Extract only Lean import artifacts in the measured transitive closure.
awk '{
  gsub(/\./, "/")
  name = ".lake/build/lib/lean/" $0
  print name ".olean"
  print name ".olean.server"
  print name ".olean.private"
  print name ".ir"
  print name ".ir.sig"
}' scripts/DifferentialGeometry.txt > "$parts/list"
test "$(wc -l < "$parts/list")" -eq 45860
cat "${archives[@]}" | zstd -dc | tar -xf - --no-same-owner -C "$dg" \
  --verbatim-files-from --files-from="$parts/list"
echo "Restored the external Lean libraries."
