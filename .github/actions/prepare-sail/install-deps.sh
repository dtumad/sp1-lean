#!/usr/bin/env bash
# Sail needs only Ubuntu packages. A third-party feed on a hosted runner can
# be unavailable even when the signed Ubuntu archives are healthy.
set -euo pipefail

sources=/etc/apt/sources.list.d/ubuntu.sources
apt_command=(sudo apt-get)
if [[ -s "$sources" ]]; then
  apt_command+=(-o "Dir::Etc::sourcelist=$sources" -o Dir::Etc::sourceparts=-
                 -o APT::Get::List-Cleanup=false)
fi
"${apt_command[@]}" update
"${apt_command[@]}" install -y opam cmake z3 libgmp-dev pkg-config zlib1g-dev m4
