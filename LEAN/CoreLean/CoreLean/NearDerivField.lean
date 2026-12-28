module

public import CoreLean.NearDerivTrivial
public import CoreLean.DT4c
public import CoreLean.FT4
public import CoreLean.DT4a
public import CoreLean.SS6p
public import CoreLean.LAFieldNear
public import CoreLean.OldFamilyMoves

@[expose] public section

/-! # `prop:near-derivatives`: the function of the field

Proof of `prop:near-derivatives`, "The function of the field": "For `𝐀 ∈ 𝒦` the function `ψ' ≔ RD^*𝐀` vanishes, so that
the moved pair `eq:moved-pair` over the trivial pair is `(e^{ia₀𝐀}, 𝟎_𝐀)`, and `𝟎_𝐀 = J(e^{ia₀𝐀})` at the interior
bonds […]. By Proposition `prop:space-stability`(ii) the function `F(𝐀) ≔ 𝐄(X, (e^{ia₀𝐀}, 𝟎_𝐀), z)` is holomorphic on
the set of the `𝐀 ∈ 𝒦` with `‖𝐀‖_X ⩽ α₂` […] and bounded there by `S ≔ E₀e^{−κd_j(X)}`."

The moved pair is taken with `ψ' = 0` for every `𝔤^c`-valued form `𝐀`; the condition `RD^*𝐀 = 0` of `𝒦` serves in the
core only to make `ψ'` vanish, and is not needed here. Since the terms read the second entry only at the interior bonds
(`OldFamily.interior_local`), and the moved pair and the restriction of `(e^{ia₀𝐀}, J(e^{ia₀𝐀}))` agree there
(`moved_second_current`), `F` is the term at the latter restriction (`fieldTerm`), which is the pair of the
configuration `e^{ia₀𝐀}` with its current, as in the statement of the proposition.
* `liftForm`, `fieldPair`, `fieldTerm`, `movedTerm`, `fieldPair_coords_analyticAt`, `fieldPair_manifold`,
  `field_term_facts`. -/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

/-- A `𝔤^c`-valued `1`-form, as a `1`-form. -/
def liftForm (hG : G.LieInput) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    Form1 N (SequenceAverages.N0 S) :=
  fun μ x => (A μ x : Mat)

/-- **The pair `(e^{ia₀𝐀}, J(e^{ia₀𝐀}))|_X`.** -/
def fieldPair (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (A : Form1 N (SequenceAverages.N0 S)) :
    PairOn (N := N) S X :=
  restrictPair S X (expMul (aC S) A (fun _ _ => 1)) (current (aC S) hG (expMul (aC S) A (fun _ _ => 1)))

/-- **`F(𝐀) = 𝐄(X, (e^{ia₀𝐀}, J(e^{ia₀𝐀}))|_X, z)`** on the `𝔤^c`-valued forms. -/
def fieldTerm (hG : G.LieInput) (E : TermFamily (N := N) S) (X : Set (Tor (ellT S.L S.mT)))
    (z : Tor (ellT S.L S.mT)) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) : ℂ :=
  E X (fieldPair hG X (liftForm hG A)) z

omit [NeZero N] in
theorem expMul_one_apply (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    ((expMul (aC S) A (fun _ _ => 1) μ x : Matˣ) : Mat) = NormedSpace.exp ((Complex.I * aC S) • A μ x) := by
  show ((expU ((Complex.I * aC S) • A μ x) * 1 : Matˣ) : Mat) = _
  rw [mul_one, expU_val]

/-- **The coordinates of the pair of `e^{ia₀𝐀}` on `X` are holomorphic in `𝐀`.** -/
theorem fieldPair_coords_analyticAt (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT)))
    (A₀ : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    AnalyticAt ℂ (fun A => pairCoords S (fieldPair hG X (liftForm hG A))) A₀ := by
  have hcoe : ∀ μ x, AnalyticAt ℂ
      (fun A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG => liftForm hG A μ x) A₀ := fun μ x => by
    have e : (fun A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG => liftForm hG A μ x) =
        fun A => (G.lieCSubmodule hG).subtypeL
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => G.lieCSubmodule hG) x)
            ((ContinuousLinearMap.proj (R := ℂ)
              (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) μ) A)) := rfl
    rw [e]
    exact (((G.lieCSubmodule hG).subtypeL.comp ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Site (SequenceAverages.N0 S) => G.lieCSubmodule hG) x).comp (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) μ))).analyticAt A₀)
  have hent : ∀ μ x, AnalyticAt ℂ
      (fun A => ((expMul (aC S) (liftForm hG A) (fun _ _ => 1) μ x : Matˣ) : Mat)) A₀ := fun μ x => by
    have e : (fun A => ((expMul (aC S) (liftForm hG A) (fun _ _ => 1) μ x : Matˣ) : Mat)) =
        fun A => NormedSpace.exp ((Complex.I * aC S) • liftForm hG A μ x) :=
      funext fun A => expMul_one_apply _ μ x
    rw [e]
    exact (NormedSpace.exp_analytic _).comp ((hcoe μ x).fun_const_smul (c := Complex.I * aC S))
  have hcur : ∀ μ x, AnalyticAt ℂ
      (fun A => current (aC S) hG (expMul (aC S) (liftForm hG A) (fun _ _ => 1)) μ x) A₀ :=
    fun μ x => current_family_analyticAt (aC S) hG _ (fun μ' x' => hent μ' x') μ x
  have h1 : AnalyticAt ℂ (fun A => fun b : XBonds S X =>
      ((expMul (aC S) (liftForm hG A) (fun _ _ => 1) b.val.1 b.val.2 : Matˣ) : Mat)) A₀ :=
    analyticAt_pi_iff.2 fun b => hent b.val.1 b.val.2
  have h2 : AnalyticAt ℂ (fun A => fun b : XBonds S X =>
      current (aC S) hG (expMul (aC S) (liftForm hG A) (fun _ _ => 1)) b.val.1 b.val.2) A₀ :=
    analyticAt_pi_iff.2 fun b => hcur b.val.1 b.val.2
  exact AnalyticAt.prod h1 h2

/-- **The pair of `e^{ia₀𝐀}` on `X` lies on the manifold of pairs.** -/
theorem fieldPair_manifold (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT)))
    (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    fieldPair hG X (liftForm hG A) ∈ PairManifold S G X := by
  have hE : ∀ μ x, expMul (aC S) (liftForm hG A) (fun _ _ => 1) μ x ∈ G.complexified := fun μ x => by
    show expU ((Complex.I * aC S) • liftForm hG A μ x) * 1 ∈ G.complexified
    rw [mul_one, ← smul_smul]
    exact Subgroup.subset_closure ⟨_, (G.lieCSubmodule hG).smul_mem _ (A μ x).2, rfl⟩
  exact fun b => ⟨hE _ _, current_mem (aC S) hG hE _ _⟩

/-- **`𝐀 ↦ 𝐄(X, (e^{ia₀𝐀}, 𝟎_𝐀), z)`**, the term at the moved pair `eq:moved-pair` over the trivial pair with `ψ' = 0`. -/
def movedTerm (hG : G.LieInput) (E : TermFamily (N := N) S) (X : Set (Tor (ellT S.L S.mT)))
    (z : Tor (ellT S.L S.mT)) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) : ℂ :=
  E X (movedPair S hG (restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => (1 : Matˣ)))) (liftForm hG A) 0)
    z

omit [NeZero N] in
theorem move_one_eq_expMul (A : Form1 N (SequenceAverages.N0 S)) :
    MovedPlaquette.move (fun _ _ => (1 : Matˣ)) A (a0 S) = expMul (aC S) A (fun _ _ => 1) := by
  funext μ x
  show expU (Complex.I • (((a0 S : ℝ) : ℂ) • A μ x)) * 1 = expU ((Complex.I * aC S) • A μ x) * 1
  rw [smul_smul]

open Classical in
/-- **The function of the field** (see the module documentation): with the constants `a₆`, `c₁₅` of
`prop:space-stability`(ii), for `α₀, α₁ ⩽ a₆` and every `𝔤^c`-valued form `𝐀` whose first three quantities of
`eq:shift-domain` on `X` at scale `j`, at the trivial gauge field, are at most `α₂ = c₁₅ min{α₀, α₁}`, the pair of
`e^{ia₀𝐀}` on `X` lies in `𝔘^c_j(X; α₀, α₁)`, `F` is holomorphic at `𝐀` and bounded there by `E₀e^{−κd_j(X)}`, and
it equals the term at the moved pair. -/
theorem field_term_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ) (X : Set (Tor (ellT S.L S.mT))), IsLocDomain S j X →
    ∀ z ∈ S.TL j ∩ X, ∀ A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG,
      FieldBounds S X j (fun _ _ => 1) Q.βd (c₁₅ * min α₀ α₁) (liftForm hG A) →
      fieldPair hG X (liftForm hG A) ∈ T.dom.set X ∧
        AnalyticAt ℂ (fieldTerm hG T.E X z) A ∧
        ‖fieldTerm hG T.E X z A‖ ≤ E₀ * Real.exp (-κ * linearSize S j X) ∧
        fieldTerm hG T.E X z A = movedTerm hG T.E X z A := by
  classical
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hMv⟩ := config_move_facts G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅ / 2, ha₆, half_pos hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hj α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T X hXl z hz A hF
  have hone := one_value (N := N) S X
  have hm : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hrep : T.dom.ArgRep X (currentPair S hG X (fun _ _ => 1)) (restrictSupport S (fineSet S X) (fun _ _ => 1)) (fun _ => 0) :=
    ⟨trivial_pairSpaceRep G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM j X (α₀ / 2) (α₁ / 2) (half_pos hα₀).le (half_pos hα₁).le,
      T.dom.trivial_arg X⟩
  obtain ⟨hfacts, hhol⟩ := hMv S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀a hα₁a T hXl hz (fun _ _ => G.complexified.one_mem) hrep
  rw [hone] at hfacts hhol
  have hmem : ∀ A' : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG,
      FieldBounds S X j (fun _ _ => 1) Q.βd (c₁₅ * min α₀ α₁) (liftForm hG A') → fieldPair hG X (liftForm hG A') ∈ T.dom.set X ∧
        fieldTerm hG T.E X z A' = movedTerm hG T.E X z A' := fun A' hF' =>
    ⟨(hfacts _ (fun μ x => (A' μ x).2) hF').1, (hfacts _ (fun μ x => (A' μ x).2) hF').2.2⟩
  have hh : c₁₅ / 2 * min α₀ α₁ < c₁₅ * min α₀ α₁ := mul_lt_mul_of_pos_right (half_lt_self hc₁₅) hm
  obtain ⟨h1, h2⟩ := hmem A ⟨hF.sup.trans hh.le, hF.grad.trans hh.le, hF.holder.trans hh.le⟩
  -- the forms near `A` have the bounds with the whole constant
  have hlift : Continuous (fun A' : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG => liftForm hG A') :=
    continuous_pi fun μ => continuous_pi fun x => continuous_subtype_val.comp ((continuous_apply x).comp (continuous_apply μ))
  have hcont : Continuous (fun A' : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG =>
      c₁₅ / 2 * min α₀ α₁ + fbConst S j Q.βd * ‖liftForm hG A' - liftForm hG A‖) :=
    continuous_const.add (continuous_const.mul (hlift.sub continuous_const).norm)
  have hO : IsOpen {A' : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG |
      c₁₅ / 2 * min α₀ α₁ + fbConst S j Q.βd * ‖liftForm hG A' - liftForm hG A‖ < c₁₅ * min α₀ α₁} := isOpen_lt hcont continuous_const
  have hAO : A ∈ {A' : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG |
      c₁₅ / 2 * min α₀ α₁ + fbConst S j Q.βd * ‖liftForm hG A' - liftForm hG A‖ < c₁₅ * min α₀ α₁} := by
    show c₁₅ / 2 * min α₀ α₁ + fbConst S j Q.βd * ‖liftForm hG A - liftForm hG A‖ < _
    rw [sub_self, norm_zero, mul_zero, add_zero]; exact hh
  have hliftL : Differentiable ℂ (fun A' : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG => liftForm hG A') :=
    differentiable_pi.2 fun μ => differentiable_pi.2 fun x =>
      ((G.lieCSubmodule hG).subtypeL.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => G.lieCSubmodule hG) x).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) μ))).differentiable
  have hd := hhol hO (liftForm hG) hliftL.differentiableOn fun A' (hA' : _ < _) => by
    have h3 := hF.of_near (G := G) (H' := liftForm hG A') (fun _ _ => G.carrier.one_mem) Q.βd_pos.le
    exact ⟨fun μ x => (A' μ x).2, h3.sup.trans hA'.le, h3.grad.trans hA'.le, h3.holder.trans hA'.le⟩
  exact ⟨h1, HoloOsgood.analyticOnNhd_of_differentiableOn hO hd A hAO,
    T.bound X hXl z hz _ h1, h2⟩

end RetainedSmallField
end CoreLean

end
