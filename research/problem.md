# TLCA 24. On the equational meaning of deeds

[Böhm's question](https://tlca.di.unito.it/opltlca/problem24.pdf) asks what solutions of D(F) S = D(G) S tell us about solutions of F X = G X. The sheet uses the same unknown letter twice. We distinguish the two witnesses and also ask whether one can reuse the very same term. There is no prescribed yes/no conjecture.

Work in pure finite untyped lambda syntax modulo alpha. Applications associate left. Use unrestricted beta conversion, including under abstractions, as in [Barendregt, Coda](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27). Neither candidate must normalize. Seek closed X. Separate closed S from open S. No eta rule for equations. For any beta normal form F with exactly m leading lambdas, m ≥ 0, put D(F) = λs.F (s c₁) ... (s cₘ) with fresh s. Use the same marker sequence on both sides, distinct closed beta-eta normal forms. Study also explicit decoders. A deed is a closed beta normal form with exactly one leading lambda. Normalize the displayed encoding before checking this.

The sheet says arbitrary normal forms. Test open inputs and unequal arities separately. Barendregt's formulation motivates the common positive arity closed case. Check what data the encoding loses before using injectivity. The fixed point of K gives a shared solution for any two deeds, so existence alone is weak.

[A001](approaches/A001.md) asks for exact recovery, by a single generic test or quantified closed tests, plus limits on weaker data. Compare projections with unused final binders. A counterexample to unqualified recovery leaves restricted recovery in scope. No assumption of decidability, priority or official resolution.
