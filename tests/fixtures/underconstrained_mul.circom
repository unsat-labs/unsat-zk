pragma circom 2.1.6;

template UnderConstrainedMul() {
    signal input x;
    signal input y;
    signal output out;
    signal tmp;

    tmp <== x * y;
    out <-- tmp;
}

component main = UnderConstrainedMul();
