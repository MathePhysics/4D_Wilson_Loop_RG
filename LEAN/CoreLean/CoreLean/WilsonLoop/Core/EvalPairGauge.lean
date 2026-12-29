module

public import CoreLean.WilsonLoop.Core.EvalPairRecursion
public import CoreLean.DT4b
public import CoreLean.WilsonLoop.Core.SmallFieldNormGauge
public import CoreLean.WilsonLoop.Lattice.GaugeTransformMem

/-!
# The `G`-transforms of upstream's evaluation data

Core `def:evaluation-pairs`(i) admits, "throughout this definition, the simultaneous
`G`-transforms of the indicated formations".  Upstream's kinds (`EvalKind`,
`Core/EvaluationPairs.lean`) have no constructor for them.  This file transforms upstream's data by
a gauge transformation of the sites (`PairData.gauge`: `𝐔^u`, `Ad_u 𝐉`, `U^u`), shows that the
moved datum is covariant (`PairData.move_gauge`, from `eq:current-covariance` and `expMul_gauge` of
`cor:direct-terms`(i)), that agreement on a set is preserved, and derives that upstream's kinds are
closed under the transforms with values in `G` over a class `𝓡` closed under them
(`EvalKind.gauge`), from the invariance of the explicit conditions and of the fields of a move.

## Main definitions

* `CoreLean.WilsonLoop.PairData.gauge`: the transform of a datum by a gauge transformation.

## Main statements

* `CoreLean.WilsonLoop.PairData.gauge_one`, `PairData.gauge_gauge`: the transforms are an action.
* `CoreLean.WilsonLoop.PairData.move_gauge`: the moved datum of the transform is the transform of
  the moved datum, by the transformed field and function.
* `CoreLean.WilsonLoop.LayerGauges.gauge`, `CoreLean.WilsonLoop.ExplicitConditions.gauge`: the
  conditions (E2) and (E1), (E3), (E4) are invariant under the transforms with values in `G`, with
  the transformed forms.
* `CoreLean.WilsonLoop.PairData.IsExplicit.gauge`, `CoreLean.WilsonLoop.IsMoveField.gauge_exact`:
  the explicit conditions and the fields of a move are invariant under the transforms with values
  in `G` (the norms by `Core/SmallFieldNormGauge.lean`).  Upstream's `IsMoveField.gauge`
  (`Core/DerivedMoves.lean`) is the version for a gauge field which agrees with `U^u` on the bonds
  of the set.
* `CoreLean.WilsonLoop.EvalKind.gauge`, `CoreLean.WilsonLoop.PairData.Represents.gauge`: upstream's
  kinds, and the representation of a datum, pass to the transforms.

## References

* Core `def:evaluation-pairs`, `def:pair-space-layers`(ii), `eq:moved-pair`,
  `eq:current-covariance`, `cor:direct-terms`(i), `lem:covariance`, `lem:norms`(iii).
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField PairConcrete LatticePaths
  Transports

namespace WilsonLoop

variable {S : SeqDom} {G : GaugeGroup N}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The transform of a datum by a gauge transformation** `u` of the sites (Core
`def:evaluation-pairs`(i), the `G`-transforms; `def:current`(ii)): `𝐔^u(b) = u(b₋)𝐔(b)u(b₊)⁻¹`,
`(Ad_u 𝐉)(b) = Ad_{u(b₋)}𝐉(b)` and `U^u`, with the same scale, label and set. -/
@[simps]
def PairData.gauge (u : Fine → GLN) (P : PairData S N) : PairData S N where
  j := P.j
  Ω := P.Ω
  X := P.X
  Ub := P.Ub.gauge u
  J := AdF1 u P.J
  U := P.U.gauge u

/-- The transform by the trivial gauge transformation is the identity. -/
@[simp]
theorem PairData.gauge_one (P : PairData S N) : P.gauge 1 = P := by
  have hJ : AdF1 1 P.J = P.J := funext₂ fun _ _ ↦ by simp only [AdF1, Pi.one_apply, Ad_one]
  simp only [PairData.gauge, Config.gauge_one, hJ]

/-- The transforms compose: `(P^u)^v = P^{vu}`. -/
theorem PairData.gauge_gauge (u v : Fine → GLN) (P : PairData S N) :
    (P.gauge u).gauge v = P.gauge (v * u) := by
  have hJ : AdF1 v (AdF1 u P.J) = AdF1 (v * u) P.J :=
    funext₂ fun _ _ ↦ by simp only [AdF1, Pi.mul_apply, Ad_mul]
  simp only [PairData.gauge, Config.gauge_gauge, hJ]

/-- **The moved datum is gauge covariant** (Core `eq:moved-pair`, `cor:direct-terms`(i)): the
moved datum of the transform by `u`, with values in `G^c`, by `(Ad_u 𝐀, Ad_u ψ')` is the transform
of the moved datum by `(𝐀, ψ')`. -/
theorem PairData.move_gauge [NeZero N] (hG : G.LieInput) {u : Fine → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (P : PairData S N) (j : ℕ) (Ω : ℕ → Set Torus)
    (X : Set Torus) (A : Forms) (ψ' : Form0 N (SequenceAverages.N0 S)) :
    (P.gauge u).move hG j Ω X (AdF1 u A) (AdF0 u ψ') = (P.move hG j Ω X A ψ').gauge u := by
  have hexp := expMul_gauge S P.Ub A u
  simp only [PairData.move, PairData.gauge, PairData.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  · rw [DirectAction.move_eq_expMul, DirectAction.move_eq_expMul]
    exact hexp
  · funext μ x
    rw [movedSecond_eq, hexp, D0_gauge, current_gauge _ hG _ hu, current_gauge _ hG _ hu]
    simp only [AdF1, movedSecond_eq, Ad_add, Ad_sub]

/-- **Agreement on a set passes to the transforms**: the transforms by `u` of two data which agree
on the bonds of `X` agree there. -/
theorem PairData.AgreeOn.gauge {X : Set Torus} {P P' : PairData S N} (h : P.AgreeOn X P')
    (u : Fine → GLN) :
    (P.gauge u).AgreeOn X (P'.gauge u) :=
  ⟨fun ν y hy ↦ by simp only [gauge_Ub, Config.gauge, h.Ub ν y hy],
    fun ν y hy ↦ by simp only [gauge_J, AdF1, h.J ν y hy],
    fun ν y hy ↦ by simp only [gauge_U, Config.gauge, h.U ν y hy]⟩

/-- **Agreement passes to the transforms.** -/
theorem PairData.Agree.gauge {P P' : PairData S N} (h : P.Agree P') (u : Fine → GLN) :
    (P.gauge u).Agree (P'.gauge u) :=
  ⟨h.j_eq, h.Ω_eq, h.X_eq, h.agreeOn.gauge u⟩

/-- **The condition (E2) is invariant under the `G`-transforms** (Core `def:pair-space-layers`(ii),
the remark after `def:pair-space`): the gauges of the boxes of `U^u` are those of `U` composed
with `u⁻¹` (`HasGaugeOn.gauge`). -/
theorem LayerGauges.gauge {Br : ℝ} {Ω : ℕ → Set Torus} {j : ℕ}
    {X : Set Torus} {r : ℕ → ℝ} {U : Config N (SequenceAverages.N0 S)}
    (h : LayerGauges S G Br Ω j X r U) {u : Fine → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    LayerGauges S G Br Ω j X r (U.gauge u) :=
  ⟨fun i hi B hB ↦ (h.box_class i hi B hB).gauge fun _ _ ↦ hu _,
    fun B hB hΩ ↦ (h.box_top B hB hΩ).gauge fun _ _ ↦ hu _⟩

/-- **The explicit conditions (E1), (E3), (E4) are invariant under the `G`-transforms** (Core
`def:evaluation-pairs`(i)): for a gauge transformation `u` with values in `G ⊂ G^c`, the
transform `(𝐔^u, Ad_u 𝐉)` with the gauge field `U^u` has them with the forms `Ad_u A'`,
`Ad_u K`, `Ad_u ψ`, `Ad_u p` and the same factors.  `exp` and the differences are covariant
(`expU_conj`, `Ds2_gauge`, `D0_gauge`, `gradU_gauge`), the transports become `u(x)U(γ)u(x')⁻¹`
(`Ad_hol_gauge_sub`), and `Ad_{u(x)}` preserves the norms (`lem:norms`(iii)). -/
theorem ExplicitConditions.gauge [NeZero N] {βd : ℝ} {Ω : ℕ → Set Torus}
    {j : ℕ} {X : Set Torus} {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {Ub : Config N (SequenceAverages.N0 S)}
    {J : Forms} {U : Config N (SequenceAverages.N0 S)} {A' : Forms}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (h : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p)
    (hComplex : G.carrier ≤ G.complexified) {u : Fine → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ (Ub.gauge u) (AdF1 u J) (U.gauge u) (AdF1 u A')
      (AdF2 u K) (AdF0 u ψ) (AdF1 u p) where
  rep μ x hx := by
    rw [Config.gauge, Config.gauge, h.rep μ x hx, AdF1, ← Ad_smul, ← expU_conj]
    group
  real_mem := Config.gauge_mem h.real_mem hu
  pair_mem := Config.gauge_mem h.pair_mem fun x ↦ hComplex (hu x)
  form_mem μ x hx := G.Ad_mem_lieC_of_mem (hu x) (h.form_mem μ x hx)
  plaq_real i x hi μ ν hμν hp := by
    rw [hs_plaq_gauge_sub_one (hu x)]; exact h.plaq_real i x hi μ ν hμν hp
  plaq_pair i x hi μ ν hμν hp := by
    rw [hs_plaq_gauge_sub_one (hu x)]; exact h.plaq_pair i x hi μ ν hμν hp
  form_sup i x hi μ hx := by
    rw [AdF1, SmallPlaquettes.norm_Ad_unitary G (hu x)]; exact h.form_sup i x hi μ hx
  form_grad i x hi μ ν hp := by
    rw [gradU_gauge, SmallPlaquettes.norm_Ad_unitary G (hu x)]
    exact h.form_grad i x hi μ ν hp
  K_mem μ ν x hμν hp := G.Ad_mem_lieC_of_mem (hu x) (h.K_mem μ ν x hμν hp)
  ψ_mem x hx := G.Ad_mem_lieC_of_mem (hu x) (h.ψ_mem x hx)
  p_mem μ x hx := G.Ad_mem_lieC_of_mem (hu x) (h.p_mem μ x hx)
  K_skew μ ν x hμν hp := by simp only [AdF2, h.K_skew μ ν x hμν hp, Ad_neg]
  second μ x hx := by
    rw [Ds2_gauge, D0_gauge]
    simp only [AdF1, h.second μ x hx, Ad_add]
  K_sup i x hi μ ν hμν hp := by
    rw [AdF2, SmallPlaquettes.norm_Ad_unitary G (hu x)]; exact h.K_sup i x hi μ ν hμν hp
  K_holder i x hi μ ν x' γ hμν hB hne hd hγ := by
    rw [AdF2, AdF2, Ad_hol_gauge_sub hγ.isPathFromTo, SmallPlaquettes.norm_Ad_unitary G (hu x)]
    exact h.K_holder i x hi μ ν x' γ hμν hB hne hd hγ
  ψ_sup i x hi hx := by
    rw [AdF0, SmallPlaquettes.norm_Ad_unitary G (hu x)]; exact h.ψ_sup i x hi hx
  ψ_holder i x hi x' γ hB hne hd hγ := by
    rw [AdF0, AdF0, Ad_hol_gauge_sub hγ.isPathFromTo, SmallPlaquettes.norm_Ad_unitary G (hu x)]
    exact h.ψ_holder i x hi x' γ hB hne hd hγ
  p_sup i x hi μ hx := by
    rw [AdF1, SmallPlaquettes.norm_Ad_unitary G (hu x)]; exact h.p_sup i x hi μ hx

/-- **The explicit conditions are invariant under the `G`-transforms** (Core
`def:evaluation-pairs`(ii): "The explicit conditions are invariant under a gauge transformation
with values in `G` which is applied to the pair, to its gauge field, and to the forms of (E4)";
with (i), the sets contain "the simultaneous `G`-transforms of the indicated formations"): the
transform of a datum with the explicit conditions by a gauge transformation with
values in `G ⊂ G^c` has them, with the forms `Ad_u A'`, `Ad_u K`, `Ad_u ψ`, `Ad_u p` (the norms are
those of unitary conjugation, the transports are covariant, and the gauges of (E2) are composed
with `u⁻¹`). -/
theorem PairData.IsExplicit.gauge [NeZero N] {hG : G.LieInput} {Q : PairSetting hG S}
    {ρ : StepRadii} (hComplex : G.carrier ≤ G.complexified) {s : PairSize}
    {P : PairData S N} (h : P.IsExplicit Q ρ s) {u : Fine → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    (P.gauge u).IsExplicit Q ρ s :=
  let ⟨hL, A', K, ψ, p, hE⟩ := h
  ⟨hL.gauge hu, AdF1 u A', AdF2 u K, AdF0 u ψ, AdF1 u p, hE.gauge hComplex hu⟩

/-- **The fields of a move are invariant under the `G`-transforms** (Core `def:evaluation-pairs`,
`eq:shift-domain`): for a gauge transformation `u` with values in `G`, `(Ad_u 𝐀, Ad_u ψ')` is a
field of a move of the same size at the transformed gauge field `U^u` (the five numbers are
formed with unitary conjugations and covariant differences and transports). -/
theorem IsMoveField.gauge_exact [NeZero N] {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ}
    {X : Set Torus} {U : Config N (SequenceAverages.N0 S)} {h : ℝ} {A : Forms}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hm : IsMoveField Q n X U h A ψ') {u : Fine → GLN}
    (hu : ∀ x, u x ∈ G.carrier) : IsMoveField Q n X (U.gauge u) h (AdF1 u A) (AdF0 u ψ') :=
  have hu' : ∀ x, (u x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    fun x ↦ G.unitary _ (hu x)
  ⟨fun μ x ↦ G.Ad_mem_lieC_of_mem (hu x) (hm.form_mem μ x),
    fun x ↦ G.Ad_mem_lieC_of_mem (hu x) (hm.fun_mem x), hm.form.gauge_of_unitary hu',
    by rw [sup0On_AdF0 hu']; exact hm.fun_sup, by rw [holder0On_gauge hu']; exact hm.fun_holder⟩

section Kind

variable [NeZero N] {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii}
  {𝓡 : Set (PairData S N)}

/-- **Upstream's kinds are closed under the `G`-transforms** (Core `def:evaluation-pairs`(i)) over a
class `𝓡` closed under them: the transform of a moved datum is the moved datum of the transform
(`PairData.move_gauge`), whose conditions hold by invariance (`PairData.IsExplicit.gauge`,
`IsMoveField.gauge_exact`). -/
theorem EvalKind.gauge (hComplex : G.carrier ≤ G.complexified) {u : Fine → GLN}
    (hu : ∀ x, u x ∈ G.carrier)
    (h𝓡 : ∀ P ∈ 𝓡, P.gauge u ∈ 𝓡) {P : PairData S N} (h : EvalKind Q ρ 𝓡 P) :
    EvalKind Q ρ 𝓡 (P.gauge u) := by
  induction h with
  | root hP => exact .root (h𝓡 _ hP)
  | moved _ hE hPj hjn hΩ hX hm ih =>
    rw [← PairData.move_gauge hG (fun x ↦ hComplex (hu x))]
    exact .moved ih (hE.gauge hComplex hu) hPj hjn hΩ hX (hm.gauge_exact hu)

/-- **The representation of a datum passes to the `G`-transforms** (Core `def:evaluation-pairs`(i)),
over a class `𝓡` closed under them. -/
theorem PairData.Represents.gauge (hComplex : G.carrier ≤ G.complexified) {u : Fine → GLN}
    (hu : ∀ x, u x ∈ G.carrier) (h𝓡 : ∀ P ∈ 𝓡, P.gauge u ∈ 𝓡) {Pd D : PairData S N}
    (h : Pd.Represents Q ρ 𝓡 D) : (Pd.gauge u).Represents Q ρ 𝓡 (D.gauge u) :=
  ⟨h.kind.gauge hComplex hu h𝓡, h.agree.gauge u, Config.gauge_mem h.real_mem hu,
    Config.gauge_mem h.pair_mem fun x ↦ hComplex (hu x)⟩

end Kind

end WilsonLoop

end CoreLean
