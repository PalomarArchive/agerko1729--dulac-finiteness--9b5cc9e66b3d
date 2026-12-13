# Nonoscillation of a finite return word

The central conclusion of §§3–6 is
[Dulac.ReturnMap.Word.admissible_trichotomy](../Dulac/ReturnMap/Realization.lean).
On some interval $0<t<b$, an admissible word is identically the identity,
strictly above the identity everywhere, or strictly below it everywhere.
In each case the interval contains no isolated fixed points. The interval
may depend on the word.

## The alphabet and the cut

[Alphabet.lean](../Dulac/ReturnMap/Alphabet.lean) specifies the formulas
required of the functions. They include analytic regular markings, power
maps with a logarithmic parameter, exponentially small paired passages,
and inverses of paired passages. A paired passage has the form
$zH(z)$, where $z=e^{-A(t)}C(t)$. The action $A$ has a positive leading
Laurent coefficient and a possible logarithmic term. $C$ can be complex
on the physical ray. The asserted equality with the output is in
$\mathbb C$.

The underlying [letter](../Dulac/ReturnMap/Word.lean) carries strict
increase, convergence to the right endpoint and the change of growth
measured by iterated logarithms. The increases and decreases in this
index give an integer height. Nonzero total height settles the sign
by growth. At height zero a cyclic cut at a lowest vertex leaves all
partial heights nonnegative. Strict order transfers the sign across
the cut. [Grammar.lean](../Dulac/ReturnMap/Grammar.lean) decomposes
the cut word by concatenation and by matching a contracting step to
an expanding step.

## Determining a chamber function from its powers

The [one-variable recovery theorem](Recovery.md) is used with
Banach-valued coefficients. [FamilyLeading.lean](../Dulac/Algebra/FamilyLeading.lean)
iterates the coefficient argument, starting with the fastest coordinate.
[InChamber](../Dulac/Algebra/Chamber.lean) records representations of
one germ over a common range of small directions. The first nonzero
collected coefficient governs the value along a separated graph. If
every coefficient vanishes, recovery gives an actual germ identity.
This last inference is essential. A general asymptotic expansion with
all coefficients zero would not suffice.

## Keeping track of every composition

The graph has coordinates $y_i=\exp(-L_i)$ with $L_i\to+\infty$ and
$L_i/L_j\to0$ for $i<j$. The induction represents a real function as a
chamber numerator evaluated at $y$ divided by a monomial in $y$. It
also retains the logarithm and **all** real powers of the current input.
Three steps make this induction possible.

* [Shearing and division](../Dulac/Scales/Bounded.lean) turn a bounded
  quotient into a chamber numerator after a change of graph. Positive
  gaps above a cutoff in each power grid give one triangular substitution
  valid for the whole support. The proof collects coefficients that
  coincide after substitution before dividing in each coordinate.
* [Adjoining exponentials](../Dulac/Scales/Actions.lean) keeps a
  represented function asymptotic to each logarithmic magnitude after
  the slowest one. All exponentials of real multiples of that function
  already have representations. A new action is compared to these
  functions in descending order. A leading proportional part can be
  removed. A remainder of intermediate growth can be inserted as a
  scale. Bounded remainders admit analytic substitution. This procedure
  replaces the manuscript's simultaneous implicit equations for old units.
* [The inverse step](../Dulac/Scales/Inverse.lean) uses the growth of
  the matched pair to obtain a leading monomial for the inverse. The
  analytic target is inverted separately. The principal complex logs
  of the two lateral factors add on the real graph. The correction to
  the leading monomial satisfies an independent scalar equation whose
  limiting derivative is nonzero. The
  [chamber implicit function theorem](../Dulac/Algebra/Implicit.lean)
  identifies its small solution.

[Grammar.realize](../Dulac/ReturnMap/Realization.lean) carries out the
induction. The resulting numerator for the displacement is subject to
recovery and the leading-term alternative. The theorem allows arbitrarily
deep nesting of contracting and expanding steps.
