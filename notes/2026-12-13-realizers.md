# Scott codes under narrow reduction

13 December 2026 · [issue 40](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/40)

The first design assigned a single code to each native value. That
would ask for a code even for an arbitrary function passed to a higher
order operation. Instead use literal codes at the two ground types
and the relation of [C030](2026-12-13-programs.md) at function types.

Take Scott codes with a final sender, using each closed subcode
literally. Numerals send either z or the call of s on the predecessor.
Trees send one of three handlers applied to the indicated child codes.
Follow each argument of a handler with I. The bodies have variable
heads, hence every code is normal by induction. Each code is closed.
The selected variable or head distinguishes the alternatives. Within
each alternative equality forces equality of the child codes and
therefore the children. Each case split consists of applications of a
multi-argument lambda followed by a sender applied to I and then an
identity step. This works for arbitrary open handlers. The tests do
not require a normal form for the handler or its result.
