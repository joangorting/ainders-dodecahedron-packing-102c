# Self-Contained Portable Makefile for Tao Constant 102c v2 RC2
# Supports macOS (clang++) and Linux x86_64/arm64 (g++ or clang++) with ZERO hardcoded paths.

CXX      ?= clang++
UNAME_M  := $(shell uname -m)
EXTRA_NO_FMA := $(if $(filter x86_64 amd64,$(UNAME_M)),-mno-fma,)
CXXFLAGS ?= -O2 -std=c++17 -Wall -Wextra -frounding-math -ffp-contract=off $(EXTRA_NO_FMA) -pthread
PYTHON   ?= python3
SYM_PY   ?= $(PYTHON)
OBJDUMP  ?= objdump
THREADS  ?= 8
TECTONIC ?= tectonic

SHA256_CMD := $(shell command -v sha256sum >/dev/null 2>&1 && echo "sha256sum" || echo "shasum -a 256")

CERT_JSON := cert_102c_m12_60grp_sealed_v4.json
SYZ_JSON  := syzygy_60_m12_exact.json
COL_HDR   := cert_102c_m12_60grp_sealed_v4_d0.h
BLK_HDR   := cert_102c_m12_60grp_sealed_v4_bulk02.h
COL_CPP   := certify_102c_collar_fast.cpp
BLK_CPP   := certify_102c_bulk_cm3_fast.cpp
COL_BIN   := certify_102c_v2_collar
BLK_BIN   := certify_102c_v2_bulk

.PHONY: all build audit-fma verify-exact verify-syzygy verify-coverage verify-quadrature test-neg lean paper verify-all clean

all: build audit-fma

$(COL_BIN): $(COL_CPP) $(COL_HDR)
	@H_SHA=$$($(SHA256_CMD) $(COL_HDR) | awk '{print $$1}'); \
	 S_SHA=$$($(SHA256_CMD) $(COL_CPP) | awk '{print $$1}'); \
	 $(CXX) $(CXXFLAGS) -I. -DCERT_HEADER=\"$(COL_HDR)\" \
	   -DCERT_HDR_SHA256=\"$$H_SHA\" -DCERT_SRC_SHA256=\"$$S_SHA\" \
	   $(COL_CPP) -o $(COL_BIN)

$(BLK_BIN): $(BLK_CPP) $(BLK_HDR)
	@H_SHA=$$($(SHA256_CMD) $(BLK_HDR) | awk '{print $$1}'); \
	 S_SHA=$$($(SHA256_CMD) $(BLK_CPP) | awk '{print $$1}'); \
	 $(CXX) $(CXXFLAGS) -I. -DCERT_HEADER=\"$(BLK_HDR)\" \
	   -DCERT_HDR_SHA256=\"$$H_SHA\" -DCERT_SRC_SHA256=\"$$S_SHA\" \
	   $(BLK_CPP) -o $(BLK_BIN)

build: $(COL_BIN) $(BLK_BIN)

audit-fma: build
	$(PYTHON) -I -S -B audit_fma.py --test
	$(PYTHON) -I -S -B audit_fma.py ./$(COL_BIN) $(OBJDUMP)
	$(PYTHON) -I -S -B audit_fma.py ./$(BLK_BIN) $(OBJDUMP)

verify-exact:
	$(PYTHON) -I verify_102c_sub937_full.py $(CERT_JSON) $(SYZ_JSON) $(COL_HDR) $(BLK_HDR) NONE --sym-python $(SYM_PY)

verify-syzygy:
	$(SYM_PY) -I prove_syzygy_60_m12_exact.py $(SYZ_JSON)

verify-coverage:
	$(PYTHON) -I verify_102c_2chart_collar_exact.py 5000

verify-quadrature:
	$(SYM_PY) -I verify_quadrature_crosscheck.py $(CERT_JSON) $(SYZ_JSON)

test-neg: build
	CXX=$(CXX) $(PYTHON) -I test_negative_controls.py

lean:
	cd lean && lake build && lake env lean check_axioms.lean && lake env leanchecker Tao102cV2

paper:
	cd paper && $(TECTONIC) tao_102c_v2_dodecahedra.tex

verify-all: build
	$(PYTHON) -I verify_all.py --sym-python $(SYM_PY) --cxx $(CXX) --logdir logs

clean:
	rm -f $(COL_BIN) $(BLK_BIN)
