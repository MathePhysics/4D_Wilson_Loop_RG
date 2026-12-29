module

public import CoreLean.PairConcrete
public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# Upstream's operators along an equality of sizes — the averages under a change of units

The lattices of upstream's concrete layer are `Site n`, with the size `n` a natural number
computed from the data (`CoreLean.MultiscaleAverages.nn h m k j = 2L^{m + (k - j)}`, `L = 2h + 1`,
for the lattice `T^{(j)}` in the units of the scale `j` of a sequence with `k` scales on a torus of
side `2L^m`).  Two sequences which are the same physical sequence in two units (the change of
units of [WL], the proof of `lem:infinite-volume`) have `m + k = m' + k'`, and their lattices
`T^{(j)}`, `j ≤ k, k'`, have sizes that are equal only propositionally.  This file transports
upstream's operators along such equalities.

## Main definitions

* `CoreLean.Form0.castₗ`: the transport of `0`-forms along an equality of sizes, the counterpart of
  `CoreLean.Form1.castₗ` (`Lattice/ConfigCast.lean`).

## Main statements

* `MultiscaleAverages.nn_eq_nn`: `nn h m k j = nn h m' k' j` when `m + k = m' + k'`, `j ≤ k, k'`.
* `MultiscaleAverages.Mcfg_cast`, `Mpow_cast`: the average `M` (`def:average`) and its powers
  `M^j(U) = U^{(j)}` commute with the transport.
* `MultiscaleAverages.Qstep_cast`, `Qcomp_cast`, `SequenceOperators.QpStep_cast`, `Qpcomp_cast`:
  the linear parts `Q(V)`, `Q'(V)` and the composites `Q_j(U)`, `Q'_j(U)`
  (`eq:composite-linear-part`, `def:relative-average-order`) are conjugated by the transports.
* `PairConcrete.Bseq_cast`: the dimensionless forms `B^{(j)}` of `def:relative-average-order`
  commute with the transport.
* `SequenceOperators.D0L_cast`, `Ds1L_cast`, `hessLin_cast`, `piF0_cast`, `piF1_cast`,
  `PairConcrete.defect1_cast`, `defect3_cast`, `pairForm0_cast`, `pairForm1_cast`,
  `pairForm1_cast_cast`:
  the operators on a single lattice are conjugated by the transport, and the pairings are invariant.

## Implementation notes

* Every operator here is defined uniformly in the sizes, so each statement is proved by
  generalising the sizes (a local statement for arbitrary `n₀ = n₀'`, `n₁ = n₁'`) and `subst`.  The
  composites follow by induction on the scale, with `LinearEquiv.arrowCongr_comp`.
* The blocking factors are allowed to be given by two propositionally equal numbers `h = h'`: the
  two sequences of the application have `hS S = (S.L - 1)/2` and `hS S'` with `S'.L = S.L` only
  propositionally.

## References

* Core `def:average`, `def:relative-average-order` (`eq:composite-linear-part`),
  `def:operators`(i), `def:differences`, `def:hessian`, `def:dirichlet-domain`(i).
* [WL] proof of `lem:infinite-volume` (the change of units).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The transport of `0`-forms and of `1`-forms -/

namespace Form0

variable {n n' : ℕ}

/-- **The transport of `0`-forms along an equality of sizes**, as a complex linear equivalence:
the `0`-form `l ∘ cast⁻¹`. -/
def castₗ (h : n = n') : Form0 N n ≃ₗ[ℂ] Form0 N n' :=
  LinearEquiv.funCongrLeft ℂ _ (Site.castEquiv h.symm)

/-- The value of a transported `0`-form at a site is its value at the site transported back. -/
theorem castₗ_apply (h : n = n') (l : Form0 N n) (x : Site n') :
    castₗ h l x = l (x.cast h.symm) :=
  rfl

/-- The transported `0`-form at the transported site is the `0`-form at the site. -/
@[simp]
theorem castₗ_apply_cast (h : n = n') (l : Form0 N n) (x : Site n) :
    castₗ h l (x.cast h) = l x := by
  rw [castₗ_apply, Site.cast_symm_cast]

/-- The inverse of the transport is the transport back. -/
@[simp]
theorem castₗ_symm (h : n = n') : (castₗ (N := N) h).symm = castₗ h.symm :=
  rfl

/-- The transport along `rfl` is the identity. -/
@[simp]
theorem castₗ_rfl : castₗ (N := N) (rfl : n = n) = LinearEquiv.refl ℂ _ :=
  rfl

/-- The transports along two equalities of sizes compose. -/
@[simp]
theorem castₗ_castₗ {n'' : ℕ} (h : n = n') (h' : n' = n'') (l : Form0 N n) :
    castₗ h' (castₗ h l) = castₗ (h.trans h') l := by
  subst h h'
  rfl

end Form0

namespace Form1

variable {n n' : ℕ}

/-- The inverse of the transport of `1`-forms is the transport back. -/
@[simp]
theorem castₗ_symm (h : n = n') : (castₗ (N := N) h).symm = castₗ h.symm :=
  rfl

/-- The transport of `1`-forms along `rfl` is the identity. -/
@[simp]
theorem castₗ_rfl : castₗ (N := N) (rfl : n = n) = LinearEquiv.refl ℂ _ :=
  rfl

end Form1

/-! ### The averages under a change of units -/

namespace MultiscaleAverages

variable {h m k h' m' k' : ℕ}

/-- **The lattices `T^{(j)}` of two sequences with the same fine lattice have the same size**:
`2L^{m + (k - j)} = 2L^{m' + (k' - j)}` when `m + k = m' + k'` and `j ≤ k, k'`. -/
theorem nn_eq_nn (hh : h = h') (hmk : m + k = m' + k') {j : ℕ} (hj : j ≤ k) (hj' : j ≤ k') :
    nn h m k j = nn h' m' k' j := by
  subst hh
  rw [nn, nn]
  congr 2
  omega

/-- **The average `M` commutes with the transport along equalities of sizes.** -/
theorem Mcfg_cast (hh : h = h') {j : ℕ} (e₀ : nn h m k j = nn h' m' k' j)
    (e₁ : nn h m k (j + 1) = nn h' m' k' (j + 1)) (inN : GLN → Prop) (log : GLN → Mat)
    (V : Config N (nn h m k j)) :
    Mcfg h' m' k' inN log j (V.cast e₀) = (Mcfg h m k inN log j V).cast e₁ := by
  subst hh
  have key : ∀ {n₀ n₀' n₁ n₁' : ℕ} [NeZero n₀] [NeZero n₀'] (e₀ : n₀ = n₀') (e₁ : n₁ = n₁')
      (V : Config N n₀),
      (fun κ (y : Site n₁') ↦ AverageHolo.avgG inN log (V.cast e₀)
        (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀')) κ h (2 * h + 1)) =
      Config.cast e₁ (fun κ (y : Site n₁) ↦ AverageHolo.avgG inN log V
        (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀)) κ h (2 * h + 1)) := by
    intro n₀ n₀' n₁ n₁' _ _ e₀ e₁ V
    subst e₀ e₁
    rfl
  exact key e₀ e₁ V

/-- **The averaged configurations `U^{(j)} = M^j(U)` commute with the change of units**: for two
sequences with the same fine lattice (`m + k = m' + k'`), the `j`-th average of the transported
configuration is the transport of the `j`-th average, `j ≤ k, k'`. -/
theorem Mpow_cast (hh : h = h') (hmk : m + k = m' + k') (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (nn h m k 0)) :
    ∀ {j : ℕ} (hj : j ≤ k) (hj' : j ≤ k'),
      Mpow h' m' k' inN log (U.cast (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _))) j =
        (Mpow h m k inN log U j).cast (nn_eq_nn hh hmk hj hj')
  | 0, _, _ => rfl
  | j + 1, hj, hj' => by
    rw [Mpow, Mpow, Mpow_cast hh hmk inN log U (by omega) (by omega)]
    exact Mcfg_cast hh _ _ inN log _

/-- **The linear part `Q(V)` of the relative average is conjugated by the transport.** -/
theorem Qstep_cast (hh : h = h') {j : ℕ} (e₀ : nn h m k j = nn h' m' k' j)
    (e₁ : nn h m k (j + 1) = nn h' m' k' (j + 1)) (V : Config N (nn h m k j)) :
    Qstep h' m' k' j (V.cast e₀) =
      (Form1.castₗ e₀).arrowCongr (Form1.castₗ e₁) (Qstep h m k j V) := by
  subst hh
  have key : ∀ {n₀ n₀' n₁ n₁' : ℕ} [NeZero n₀] [NeZero n₀'] (e₀ : n₀ = n₀') (e₁ : n₁ = n₁')
      (V : Config N n₀) (B : Form1 N n₀'),
      (fun κ (y : Site n₁') ↦ RelativeAverage.Qlin (V.cast e₀)
        (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀')) κ h B) =
      Form1.cast e₁ (fun κ (y : Site n₁) ↦ RelativeAverage.Qlin V
        (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀)) κ h (Form1.cast e₀.symm B)) := by
    intro n₀ n₀' n₁ n₁' _ _ e₀ e₁ V B
    subst e₀ e₁
    rfl
  exact LinearMap.ext fun B ↦ key e₀ e₁ V B

/-- **The composite `Q_j(U)` (`eq:composite-linear-part`) is conjugated by the change of units**:
for two sequences with the same fine lattice, `Q_j` of the transported configuration is the
conjugate of `Q_j` by the transports of the `1`-forms of `T^{(0)}` and of `T^{(j)}`,
`j ≤ k, k'`. -/
theorem Qcomp_cast (hh : h = h') (hmk : m + k = m' + k') (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (nn h m k 0)) :
    ∀ {j : ℕ} (hj : j ≤ k) (hj' : j ≤ k'),
      Qcomp h' m' k' inN log (U.cast (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _))) j =
        (Form1.castₗ (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _))).arrowCongr
          (Form1.castₗ (nn_eq_nn hh hmk hj hj')) (Qcomp h m k inN log U j)
  | 0, _, _ => by ext; simp
  | j + 1, hj, hj' => by
    rw [Qcomp_succ, Qcomp_succ, Mpow_cast hh hmk inN log U (by omega) (by omega),
      Qcomp_cast hh hmk inN log U (by omega) (by omega), Qstep_cast hh _ (nn_eq_nn hh hmk hj hj'),
      ← LinearEquiv.arrowCongr_comp]

end MultiscaleAverages

namespace PairConcrete

open MultiscaleAverages

variable {h m k h' m' k' : ℕ}

/-- **The dimensionless forms `B^{(j)} = a_j A^{(j)}` of `def:relative-average-order` commute with
the change of units**, `j ≤ k, k'`. -/
theorem Bseq_cast (hh : h = h') (hmk : m + k = m' + k')
    (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (nn h m k 0)) (B₀ : Form1 N (nn h m k 0)) :
    ∀ {j : ℕ} (hj : j ≤ k) (hj' : j ≤ k'),
      Bseq h' m' k' inN log (U.cast (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _)))
          (Form1.cast (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _)) B₀) j =
        Form1.cast (nn_eq_nn hh hmk hj hj') (Bseq h m k inN log U B₀ j)
  | 0, _, _ => rfl
  | j + 1, hj, hj' => by
    have ih := Bseq_cast hh hmk inN log U B₀ (j := j) (by omega) (by omega)
    have hM := Mpow_cast hh hmk inN log U (j := j) (by omega) (by omega)
    have key : ∀ {n₀ n₀' n₁ n₁' : ℕ} [NeZero n₀] [NeZero n₀'] (e₀ : n₀ = n₀') (e₁ : n₁ = n₁')
        (V : Config N n₀) (B : Form1 N n₀),
        (fun κ (y : Site n₁') ↦ RelativeAverage.relLog (V.cast e₀) (Form1.cast e₀ B)
          (fun ν ↦ (((2 * h' + 1) * (y ν).val : ℕ) : ZMod n₀')) κ h') =
        Form1.cast e₁ (fun κ (y : Site n₁) ↦ RelativeAverage.relLog V B
          (fun ν ↦ (((2 * h' + 1) * (y ν).val : ℕ) : ZMod n₀)) κ h') := by
      intro n₀ n₀' n₁ n₁' _ _ e₀ e₁ V B
      subst e₀ e₁
      rfl
    subst hh
    rw [Bseq, Bseq, hM, ih]
    exact key _ _ _ _

end PairConcrete

namespace SequenceOperators

open MultiscaleAverages

variable {h m k h' m' k' : ℕ}

/-- **The block average `Q'(V)` (`eq:block-average`) is conjugated by the transport.** -/
theorem QpStep_cast (hh : h = h') {j : ℕ} (e₀ : nn h m k j = nn h' m' k' j)
    (e₁ : nn h m k (j + 1) = nn h' m' k' (j + 1)) (V : Config N (nn h m k j)) :
    QpStep h' m' k' j (V.cast e₀) =
      (Form0.castₗ e₀).arrowCongr (Form0.castₗ e₁) (QpStep h m k j V) := by
  subst hh
  have key : ∀ {n₀ n₀' n₁ n₁' : ℕ} [NeZero n₀] [NeZero n₀'] (e₀ : n₀ = n₀') (e₁ : n₁ = n₁')
      (V : Config N n₀) (l : Form0 N n₀'),
      (fun y : Site n₁' ↦ RelativeAverage.blockAvg (V.cast e₀) l
        (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀')) h) =
      Form0.castₗ e₁ (fun y : Site n₁ ↦ RelativeAverage.blockAvg V (Form0.castₗ e₀.symm l)
        (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀)) h) := by
    intro n₀ n₀' n₁ n₁' _ _ e₀ e₁ V l
    subst e₀ e₁
    rfl
  exact LinearMap.ext fun l ↦ key e₀ e₁ V l

/-- **The composite block average `Q'_j(U)` is conjugated by the change of units**, `j ≤ k, k'`. -/
theorem Qpcomp_cast (hh : h = h') (hmk : m + k = m' + k') (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (nn h m k 0)) :
    ∀ {j : ℕ} (hj : j ≤ k) (hj' : j ≤ k'),
      Qpcomp h' m' k' inN log (U.cast (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _))) j =
        (Form0.castₗ (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _))).arrowCongr
          (Form0.castₗ (nn_eq_nn hh hmk hj hj')) (Qpcomp h m k inN log U j)
  | 0, _, _ => LinearMap.ext fun l ↦
    ((Form0.castₗ (nn_eq_nn hh hmk (Nat.zero_le _) (Nat.zero_le _))).apply_symm_apply l).symm
  | j + 1, hj, hj' => by
    rw [Qpcomp_succ, Qpcomp_succ, Mpow_cast hh hmk inN log U (by omega) (by omega),
      Qpcomp_cast hh hmk inN log U (by omega) (by omega),
      QpStep_cast hh _ (nn_eq_nn hh hmk hj hj'), ← LinearEquiv.arrowCongr_comp]

/-! ### The operators on a single lattice -/

variable {n n' : ℕ} (e : n = n')

/-- `D_U` on `0`-forms is conjugated by the transport. -/
theorem D0L_cast (a : ℂ) (U : Config N n) :
    D0L a (U.cast e) = (Form0.castₗ e).arrowCongr (Form1.castₗ e) (D0L a U) := by
  subst e
  ext
  rfl

/-- `D^*_U` on `1`-forms is conjugated by the transport. -/
theorem Ds1L_cast (a : ℂ) (U : Config N n) :
    Ds1L a (U.cast e) = (Form1.castₗ e).arrowCongr (Form0.castₗ e) (Ds1L a U) := by
  subst e
  ext
  rfl

/-- `Δ(U)` of `def:hessian` is conjugated by the transport. -/
theorem hessLin_cast [NeZero n] [NeZero n'] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {a : ℂ} (ha : a ≠ 0) (U : Config N n) :
    hessLin a hG ha (U.cast e) = (Form1.castₗ e).conj (hessLin a hG ha U) := by
  subst e
  ext
  rfl

/-- The compression of `0`-forms of the transported domain is the conjugated compression. -/
theorem piF0_cast {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site n)) :
    piF0 hG (Site.cast e '' ΩD) = (Form0.castₗ e).conj (piF0 hG ΩD) := by
  subst e
  rw [show Site.cast (rfl : n = n) = id from rfl, Set.image_id]
  ext
  rfl

/-- The compression of `1`-forms of the transported domain is the conjugated compression. -/
theorem piF1_cast {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site n)) :
    piF1 hG (Site.cast e '' ΩD) = (Form1.castₗ e).conj (piF1 hG ΩD) := by
  subst e
  rw [show Site.cast (rfl : n = n) = id from rfl, Set.image_id]
  ext
  rfl

/-- The pairing of `0`-forms is invariant under the transport. -/
theorem pairForm0_cast [NeZero n] [NeZero n'] (a : ℂ) :
    LinearMap.BilinForm.congr (Form0.castₗ e) (pairForm0 (N := N) (n := n) a) = pairForm0 a := by
  subst e
  ext
  rfl

end SequenceOperators

namespace ConcretePairing

variable {n n' : ℕ} (e : n = n')

/-- The pairing of `1`-forms is invariant under the transport. -/
theorem pairForm1_cast [NeZero n] [NeZero n'] (a : ℂ) :
    LinearMap.BilinForm.congr (Form1.castₗ e) (pairForm1 (N := N) (n := n) a) =
      pairForm1 a := by
  subst e
  ext
  rfl

/-- The pairing of two transported `1`-forms is their pairing (`pairForm1_cast`). -/
@[simp]
theorem pairForm1_cast_cast [NeZero n] [NeZero n'] (a : ℂ) (A A' : Form1 N n) :
    pairForm1 a (Form1.cast e A) (Form1.cast e A') = pairForm1 a A A' := by
  subst e
  rfl

end ConcretePairing

namespace PairConcrete

variable {n n' : ℕ} (e : n = n')

/-- The bilinear map `(λ, B) ↦ i[λ(b₋), B(b)] - i[B(b), Ad_{U(b)}λ(b₊)]` of the gauge defect is
conjugated by the transport. -/
theorem defect1_cast (U : Config N n) :
    defect1 (U.cast e) =
      (Form0.castₗ e).arrowCongr ((Form1.castₗ e).arrowCongr (Form1.castₗ e))
        (defect1 U) := by
  subst e
  ext
  rfl

/-- The bilinear map `(λ, λ') ↦ -i[λ(b₋), (D_Uλ')(b)]` of the gauge defect is conjugated by the
transport. -/
theorem defect3_cast (a : ℂ) (U : Config N n) :
    defect3 a (U.cast e) =
      (Form0.castₗ e).arrowCongr ((Form0.castₗ e).arrowCongr (Form1.castₗ e))
        (defect3 a U) := by
  subst e
  ext
  rfl

end PairConcrete

end CoreLean
