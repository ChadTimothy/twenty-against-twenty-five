#!/bin/sh
set -eu
build=$(mktemp -d)
trap 'rm -f "$build"/*.olean; rmdir "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for name in Twenty Tail Context41 Play41 Outcome41 Mixed41 Support41 Machine41 Digits41 Unit41 Quotient41 Nonregular41 Classification41
do
  echo "Checking $name"
  lean -j1 -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
  (cd "$build"; leanchecker -v "$name")
done
