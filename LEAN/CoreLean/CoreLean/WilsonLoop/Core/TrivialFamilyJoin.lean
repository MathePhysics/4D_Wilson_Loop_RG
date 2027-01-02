module

public import CoreLean.WilsonLoop.Core.OldTermDomain
public import CoreLean.WilsonLoop.Core.StepRepReal
public import CoreLean.WilsonLoop.Core.SpaceNumbers
public import CoreLean.WilsonLoop.Core.TrivialFamilyPairs

/-!
# The join of the point of a family over the trivial gauge field

Supplement, the paragraph after `lem:free-field-pairs`, for the set `𝔓_j(X)` of Core
`def:derived-terms` (`derivedOver`): the point `q_i` of a family over the trivial gauge field with
the fixed radii is joined to real pairs within `𝔈°_{j}(X; ρ̄)` of run B by the family itself, on
the segment from `-i` to `i`. Along the join the field and the forms are those of the family
extended by zero from the cells of `X` (`pairForms`), so that the configuration and the second
entry are holomorphic on the whole torus; the explicit conditions are read with the forms of the
family on `X⁺`.

## Main statements

* `pairForms_second_of_interior`, `analyticAt_pairForms`: the forms extended by zero give the
  second entry at the interior bonds, and are holomorphic with the forms (they are real with the
  forms by `WalkFamilies.pairForms_isReal`).
* `JoinedToReal.of_ball`: a family holomorphic on a disc of radius `> 1`, real near `0`, with
  values in the class, joins its value at `i` to real pairs.
* `IsLocalShift.IsTrivialFamily.isDeepPair_join`: the pairs of the join are pairs of
  `𝔈°_{j}(X; ρ̄)` with the free field over the trivial root.
* `IsLocalShift.IsTrivialFamily.point_mem_derivedOver`: the point `q_i` is a pair of `derivedOver`.

## Implementation notes

The join does not choose logarithms or forms of the explicit conditions at each parameter: the
field is the form `A'_ϑ` of the family and the forms of (E4) are `𝔰_ϑ`, which are holomorphic in
`ϑ`.
`JoinedToReal` reads the continuation of Core `def:other-terms`: in the maintainers' reading of
Core `def:derived-terms` (MathePhysics/4D_Wilson_Loop_RG#114) the join to real pairs is part of
the formation, so that `derivedOver` is the source's set `𝔓_j(X)`.

## References

* Supplement `lem:free-field-pairs`, `def:regular-families`, the paragraph "a family over the
  trivial gauge field with the fixed radii".
* Core `def:derived-terms`, `def:evaluation-pairs`, `def:other-terms`.
-/

@[expose] public section

open Set Metric Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField RetainedVariational
  PairConcrete LatticePaths WilsonLoop Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

/-! ### Forms extended by zero -/

section PairForms

variable {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ}
  {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
  {p : Form1 N (SequenceAverages.N0 S)}

omit [NeZero N] in
@[simp] theorem pairForms_A : (pairForms S X A' K ψ p).A = formValue S X A' := rfl

omit [NeZero N] in
@[simp] theorem pairForms_base : (pairForms S X A' K ψ p).base = 0 := rfl

omit [NeZero N] in
/-- **The second entry of the forms extended by zero** is that of the forms at the interior bonds
of `X`. -/
theorem pairForms_second_of_interior (V : Config N (SequenceAverages.N0 S)) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S (fineSet S X) μ x) :
    (pairForms S X A' K ψ p).second V μ x =
      Ds2 (aC S) V K μ x + D0 (aC S) V ψ μ x + p μ x := by
  have hK (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) (hne : ν ≠ μ)
      (hy : PlaqIn (fineSet S X) ν μ y) : (pairForms S X A' K ψ p).K ν μ y = K ν μ y :=
    ite_eq_left ⟨hne, hy⟩
  have hψ (y : Site (SequenceAverages.N0 S)) (hy : y ∈ fineSet S X) :
      (pairForms S X A' K ψ p).ψ y = ψ y := ite_eq_left hy
  have e₁ : Ds2 (aC S) V (pairForms S X A' K ψ p).K μ x = Ds2 (aC S) V K μ x :=
    Ds2_congr_stencil (fun _ _ ↦ rfl) fun ν hν ↦
      ⟨hK ν x hν (plaqIn_swap (hx.2 ν hν).1), hK ν _ hν (plaqIn_swap (hx.2 ν hν).2)⟩
  have e₂ : D0 (aC S) V (pairForms S X A' K ψ p).ψ μ x = D0 (aC S) V ψ μ x := by
    unfold D0 Dfw
    rw [hψ _ hx.1.1, hψ _ hx.1.2]
  have e₃ : (pairForms S X A' K ψ p).p μ x = p μ x := ite_eq_left hx
  unfold BaseForms.second
  rw [e₁, e₂, e₃]

omit [NeZero N] in
/-- **The forms extended by zero are holomorphic** at `e₀` if the forms are holomorphic where they
are kept. -/
theorem analyticAt_pairForms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e₀ : E}
    {A' : E → XBonds S X → Matrix (Fin N) (Fin N) ℂ} {K : E → Form2 N (SequenceAverages.N0 S)}
    {ψ : E → Form0 N (SequenceAverages.N0 S)} {p : E → Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ b, AnalyticAt ℂ (fun e ↦ A' e b) e₀)
    (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → AnalyticAt ℂ (fun e ↦ K e μ ν x) e₀)
    (hψ : ∀ x ∈ fineSet S X, AnalyticAt ℂ (fun e ↦ ψ e x) e₀)
    (hp : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → AnalyticAt ℂ (fun e ↦ p e μ x) e₀) :
    (∀ μ x, AnalyticAt ℂ (fun e ↦ (pairForms S X (A' e) (K e) (ψ e) (p e)).A μ x) e₀) ∧
    (∀ μ ν x, AnalyticAt ℂ (fun e ↦ (pairForms S X (A' e) (K e) (ψ e) (p e)).K μ ν x) e₀) ∧
    (∀ x, AnalyticAt ℂ (fun e ↦ (pairForms S X (A' e) (K e) (ψ e) (p e)).ψ x) e₀) ∧
    ∀ μ x, AnalyticAt ℂ (fun e ↦ (pairForms S X (A' e) (K e) (ψ e) (p e)).p μ x) e₀ := by
  refine ⟨fun μ x ↦ ?_, fun μ ν x ↦ ?_, fun x ↦ ?_, fun μ x ↦ ?_⟩ <;>
    simp only [pairForms, formValue] <;> split_ifs with hx
  exacts [hA _, analyticAt_const, hK _ _ _ hx.1 hx.2, analyticAt_const, hψ _ hx, analyticAt_const,
    hp _ _ hx, analyticAt_const]

end PairForms

/-! ### Joins on a disc -/

omit [NeZero N] in
/-- **A family on a disc joins its value at `i` to real pairs** (Core `def:other-terms`, the
continuation along a formation, as Lean's `JoinedToReal` has it): a family of pairs with a fixed
label and gauge field, with forms, holomorphic on the disc `|z| < R` with `R > 1`, real with real
forms at the real parameters near `0`, and with values in the class `𝔓` on the disc. -/
theorem JoinedToReal.of_ball {S : SeqDom} {𝔓 : Set (PairData S N × BaseForms N S)}
    (Pz : ℂ → PairData S N) (Fz : ℂ → BaseForms N S) {R : ℝ} (hR : 1 < R)
    (hfix : ∀ z, (Pz z).j = (Pz Complex.I).j ∧ (Pz z).Ω = (Pz Complex.I).Ω ∧
      (Pz z).X = (Pz Complex.I).X ∧ (Pz z).U = (Pz Complex.I).U)
    (han : ∀ z ∈ ball (0 : ℂ) R, (∀ μ x, AnalyticAt ℂ (fun t ↦ ((Pz t).Ub μ x : Mat)) z) ∧
      (∀ μ x, AnalyticAt ℂ (fun t ↦ (Pz t).J μ x) z) ∧ FormsAnalyticAt (Pz Complex.I).X Fz z)
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, (Pz t).IsReal G ∧ FormsReal G (Pz Complex.I).X (Fz t))
    (hmem : ∀ z ∈ ball (0 : ℂ) R, (Pz z, Fz z) ∈ 𝔓) :
    JoinedToReal G 𝔓 (Pz Complex.I, Fz Complex.I) := by
  have hseg (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : (y : ℂ) * Complex.I ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hy).trans_lt hR
  exact ⟨Pz, Fz, rfl, rfl, hfix, fun y hy ↦ han _ (hseg y hy), hreal,
    fun y hy ↦ hmem _ (hseg y hy)⟩

end WilsonLoop

/-! ### The join of the point of a family over the trivial gauge field -/

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} {s : A.IsLocalShift} {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)} {j : ℕ}
  {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr ρ₂ α₂ : ℝ} {F : ℂ → BaseForms N s.fine}
  {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root s.fine N)} {k' : ℕ}

/-- The forms of the family extended by zero from the cells of `X`. -/
def joinForms (X : Set (Tor (ellT A.L A.mT))) (F : BaseForms N s.fine) : BaseForms N s.fine :=
  pairForms s.fine X (restrictForm s.fine X F.A) F.K F.ψ F.p

/-- **The pair of the join** at a parameter: at the index `j + 1` of run B, with the label of the
whole torus, the gauge field `1` and the configuration and second entry of the forms extended by
zero from `X`. -/
def joinPair (j : ℕ) (X : Set (Tor (ellT A.L A.mT))) (F : BaseForms N s.fine) :
    PairData s.fine N :=
  { j := j + 1, Ω := fun _ ↦ univ, X, Ub := MovedPlaquette.move 1 (joinForms X F).A (a0 s.fine),
    J := (joinForms X F).second 1, U := 1 }

/-- **The forms of the join** at a parameter: the field extended by zero from `X`, and the forms
`𝔰_ϑ` of the family, which are those of the explicit conditions. -/
def joinPairForms (X : Set (Tor (ellT A.L A.mT))) (F : BaseForms N s.fine) : BaseForms N s.fine :=
  { A := (joinForms X F).A, K := F.K, ψ := F.ψ, p := F.p, base := 0 }

omit [NeZero N] in
theorem joinPair_Ub (j : ℕ) (X : Set (Tor (ellT A.L A.mT))) (F : BaseForms N s.fine) :
    (joinPair j X F).Ub = (joinForms X F).cfg 1 := by
  rw [joinPair, DirectAction.move_eq_expMul]
  rfl

omit [NeZero N] in
/-- The pair of forms of the family on the bonds of `X` reads the configuration of the join. -/
theorem pairOn_one_fst (j : ℕ) (X : Set (Tor (ellT A.L A.mT))) (F : BaseForms N s.fine) :
    (F.pairOn X 1).1 = restrictSupport s.fine (fineSet s.fine X) (joinPair j X F).Ub := by
  rw [BaseForms.pairOn, restrictPair, joinPair, joinForms, pairForms_A,
    restrictSupport_move_formValue_restrictForm, BaseForms.cfg, DirectAction.move_eq_expMul]

omit [NeZero N] in
/-- The second entry of the join agrees with that of the family at the interior bonds of `X`. -/
theorem joinPair_J (j : ℕ) (X : Set (Tor (ellT A.L A.mT))) (F : BaseForms N s.fine) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 s.fine)} (hx : IsInteriorBond s.fine (fineSet s.fine X) μ x) :
    (joinPair j X F).J μ x = F.second 1 μ x :=
  pairForms_second_of_interior 1 hx

/-- **The pairs of the join are pairs of `𝔈°_{j}(X; ρ̄)`** (Supplement `lem:free-field-pairs` with
the trivial pair as `(𝐔₀, 𝐉₀)`): at every `ϑ` with `|ϑ| < 4` the pair of the join, with the forms of
the join, is a pair with the free field `A'_ϑ` extended by zero over the trivial root. -/
theorem IsTrivialFamily.isDeepPair_join
    (h : s.IsTrivialFamily QA QB Lt j X α₀ α₁ αr ρ₂ α₂ F) (hρ : ρ.IsFreeFieldRadii r₀ r₁)
    (hK : 1 ≤ ρ.Kreg) (hreg : ∀ i, 0 ≤ ρ.reg i) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hρ₂ : ρ₂ ≤ c * r₀) (hk : j + 1 ≤ s.fine.k) (hk' : j + 1 ≤ k')
    (hr : trivialRoot s.fine N k' ∈ 𝓡₀) {ϑ : ℂ} (hϑ : ϑ ∈ ball (0 : ℂ) 4) :
    IsDeepPair QB ρ r₀ r₁ c 𝓡 𝓡₀ (j + 1) X (joinPair j X (F ϑ), joinPairForms X (F ϑ)) := by
  have hX : fineSet s.fine X ⊆ fineSet s.fine (plusDomain A X) :=
    preimage_mono (subset_plusDomain A X)
  have hon (μ x) (hx : x ∈ bondsOf (fineSet s.fine X) μ) :
      (joinForms X (F ϑ)).A μ x = (F ϑ).A μ x := formValue_on s.fine _ hx
  have hmem (μ x) : (joinForms X (F ϑ)).A μ x ∈ G.lieC :=
    formValue_restrictForm_mem (fun μ y hy ↦ h.form_mem ϑ hϑ μ y ⟨hX hy.1, hX hy.2⟩) μ x
  have hrep := h.rep ϑ hϑ
  -- the free field, with the second entry of the family, then of the join
  have hfree₀ := freeField_isFreeField (c := c) (Ub := (F ϑ).cfg 1) (J'' := (F ϑ).second 1) hρ hα₀
    hk hmem (by rw [sup1On_congr hon]; exact (h.sup1On_le hϑ).trans hρ₂)
    (by rw [supGradOn_congr hon]; exact (h.supGradOn_le hϑ).trans hρ₂) hrep
  have hfree : IsFreeField QB (ρ.const r₀ r₁ c) (j + 1) X 1 (joinForms X (F ϑ)).A
      ((joinForms X (F ϑ)).second 1) :=
    ⟨hfree₀.form_mem, hfree₀.form_sup, hfree₀.form_grad,
      IsOfSize.congr_interior (fun _ _ hx ↦ joinPair_J j X (F ϑ) hx) hfree₀.second⟩
  -- the explicit conditions, with the forms `𝔰_ϑ` of the family on `X⁺`
  obtain ⟨h₀, h₁, h₂⟩ := hρ.le_factor_mul (c := c) hα₀ hα₁ .large (j + 1)
  have hα₀0 : 0 ≤ α₀ := hrep.second_size.1
  have hq := PairData.explicitConditions_of_rep (P := joinPair j X (F ϑ))
    (d := (ρ.const r₀ r₁ c).factor .large (j + 1)) (ρ₀ := (ρ.const r₀ r₁ c).ρ₀)
    (ρ₁ := (ρ.const r₀ r₁ c).ρ₁) (CJ := (ρ.const r₀ r₁ c).CJ)
    (fun _ _ ↦ subset_rfl) (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ G.carrier.one_mem)
    (by rw [joinPair_Ub]; exact expMul_mem_complexified hG (fun _ _ ↦ G.complexified.one_mem) hmem)
    (pairOn_one_fst j X (F ϑ)) hrep (subset_plusDomain A X) (h.forms ϑ hϑ)
    (fun _ _ hx ↦ joinPair_J j X (F ϑ) hx) h₀ h₁ ((half_le_self hα₀0).trans h₂)
  exact hfree.isDeepPair (F₀ := 0) hρ hr
    ⟨hk', rfl, fun _ _ ↦ subset_rfl, fun _ _ ↦ subset_rfl, subset_univ _⟩
    (hρ.isExplicit_trivial QB (j + 1) X) (fun _ _ _ _ ↦ trivial) ⟨rfl, fun _ _ _ _ _ _ ↦ trivial⟩
    (hρ.hasBaseForm_one hK hreg rfl rfl rfl) hq

/-- **The point of a family over the trivial gauge field is a pair of Lean's joined class
`derivedOver`** (Supplement, the paragraph after `lem:free-field-pairs`, for the set `𝔓_j(X)` as
Lean's `derivedOver` has it): in the setting of `IsTrivialFamily.pairOn_mem_deepRepOver`, the point
`q_i` is joined to real pairs within `𝔈°_{j}(X; ρ̄)` of run B. The join is the family on the
segment from `-i` to `i` (`joinPair`, `IsTrivialFamily.isDeepPair_join`); it is real at the real
parameters by the property (iii) of a regular family. -/
theorem IsTrivialFamily.point_mem_derivedOver
    (h : s.IsTrivialFamily QA QB Lt j X α₀ α₁ αr ρ₂ α₂ F) (hρ : ρ.IsFreeFieldRadii r₀ r₁)
    (hK : 1 ≤ ρ.Kreg) (hreg : ∀ i, 0 ≤ ρ.reg i) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hρ₂ : ρ₂ ≤ c * r₀) (hk : j + 1 ≤ s.fine.k) (hk' : j + 1 ≤ k')
    (hr : trivialRoot s.fine N k' ∈ 𝓡₀) :
    ((s.familyPoint F).pairOn X 1, restrictSupport s.fine (fineSet s.fine X) 1) ∈
      derivedOver QB ρ r₀ r₁ c 𝓡 𝓡₀ (j + 1) α₀ α₁ X := by
  have hX : fineSet s.fine X ⊆ fineSet s.fine (plusDomain A X) :=
    preimage_mono (subset_plusDomain A X)
  -- the forms extended by zero are holomorphic on the disc and real on `[-2, 2]`
  have han (z : ℂ) (hz : z ∈ ball (0 : ℂ) 4) := by
    have a := h.analyticAt z hz
    exact analyticAt_pairForms (S := s.fine) (X := X)
      (A' := fun t ↦ restrictForm s.fine X (F t).A) (K := fun t ↦ (F t).K)
      (ψ := fun t ↦ (F t).ψ) (p := fun t ↦ (F t).p) (fun b ↦ a.A _ _ ⟨hX b.2.1, hX b.2.2⟩)
      (fun μ ν x hne hP ↦ a.K μ ν x hne (plaqIn_mono s.fine hX hP)) (fun x hx ↦ a.ψ x (hX hx))
      (fun μ x hI ↦ a.p μ x (interior_mono s.fine hX hI))
  refine ⟨joinPair j X (F Complex.I), joinPairForms X (F Complex.I), ?_,
    pairOn_one_fst j X (F Complex.I), fun b hb ↦ (joinPair_J j X (F Complex.I) hb).symm, rfl,
    _, h.rep _ I_mem_ball_four⟩
  refine JoinedToReal.of_ball (fun z ↦ joinPair j X (F z)) (fun z ↦ joinPairForms X (F z))
    (R := 4) (by norm_num) (fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩) (fun z hz ↦ ?_) ?_
    (fun z hz ↦ h.isDeepPair_join hρ hK hreg hα₀ hα₁ hρ₂ hk hk' hr hz)
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := han z hz
    have a := h.analyticAt z hz
    obtain ⟨b₁, b₂⟩ := analyticAt_forms (P := fun t ↦ joinForms X (F t)) 1 a₁ a₂ a₃ a₄
    refine ⟨fun μ x ↦ ?_, b₂, ⟨fun μ x _ ↦ a₁ μ x,
      fun μ ν x hne hP ↦ a.K μ ν x hne (plaqIn_mono s.fine hX hP), fun x hx ↦ a.ψ x (hX hx),
      fun μ x hI ↦ a.p μ x (interior_mono s.fine hX hI), fun _ _ _ ↦ analyticAt_const⟩⟩
    simp only [joinPair_Ub]
    exact b₁ μ x
  · filter_upwards [Icc_mem_nhds (show (-2 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 2 by norm_num)]
      with t ht
    have a := h.real t ht
    have u := WalkFamilies.pairForms_isReal (S := s.fine) (W := X)
      (A' := restrictForm s.fine X (F t).A) hG
      (fun b ↦ a.A _ _ ⟨hX b.2.1, hX b.2.2⟩)
      (fun μ ν x hne hP ↦ a.K μ ν x hne (plaqIn_mono s.fine hX hP)) (fun x hx ↦ a.ψ x (hX hx))
      (fun μ x hI ↦ a.p μ x (interior_mono s.fine hX hI))
    obtain ⟨q₁, q₂⟩ := u.pair_mem (U := 1) hG fun _ _ ↦ G.carrier.one_mem
    refine ⟨fun μ x ↦ ⟨?_, q₂ μ x⟩, ⟨fun μ x _ ↦ u.A μ x,
      fun μ ν x hne hP ↦ a.K μ ν x hne (plaqIn_mono s.fine hX hP), fun x hx ↦ a.ψ x (hX hx),
      fun μ x hI ↦ a.p μ x (interior_mono s.fine hX hI), fun _ _ _ ↦ G.zero_mem_lie⟩⟩
    rw [joinPair_Ub]
    exact q₁ μ x

end Lattices.SeqDom.IsLocalShift

end CoreLean
