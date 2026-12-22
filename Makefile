CXX ?= g++
CXXFLAGS ?= -O2 -std=c++17 -Wall -Wextra

.PHONY: all diag clean

all: solver

solver: src/solver.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

diag: src/solver.cpp
	$(CXX) $(CXXFLAGS) -DDIAG -o solver_diag $<

clean:
	rm -f solver solver_diag
