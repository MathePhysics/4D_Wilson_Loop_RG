module

public import CoreLean.NearDerivCauchy
public import CoreLean.NearDerivField

@[expose] public section

/-! # `prop:near-derivatives`: the norm `‖·‖_X` as a supremum of linear expressions

Proof of `prop:near-derivatives`, "The function of the field": "for `𝐀 ∈ 𝒦` let `‖𝐀‖_X` be the largest of the first three
numbers of `eq:shift-domain` on `X`; each of them is a supremum of norms of expressions which are linear in `𝐀`."

`‖𝐀‖_X = max{a_j‖𝐀‖_{∞,X}, a_j²‖∇_{id}𝐀‖_{∞,X}, a_j²‖∇_{id}𝐀‖^{(j)}_{β,X}}` (`xNormF`, on the `1`-forms). The three
families of linear maps are the values `a_j𝐀_μ(x)` at the bonds of `X`, the gradients `a_j²(∇_{id}𝐀)_{μν}(x)` at the
plaquettes of `X` (`gradL`), and the weighted differences `a_j²(d(x, x')/L^j)^{−β}((∇_{id}𝐀)(x') − (∇_{id}𝐀)(x))` of the
Hölder number (the transport along the trivial gauge field is the identity); `xNormF_isSupOf` is the statement that
`‖·‖_X` is the supremum of their norms. On the `𝔤^c`-valued forms `‖𝐀‖_X ≔ ‖𝐀‖_X` of the form (`xNorm`, `liftFormL`).
* `evL`, `gradL`, `gradL_apply`, `xNormF`, `xNormF_isSupOf`, `xNormF_nonneg`, `fieldBounds_of_xNormF`,
  `liftFormL`, `xNorm`, `xNorm_isSupOf`, `IsSupOf.comp`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- The value `𝐀_μ(x)`. -/
def evL (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) x).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) μ)

/-- The gradient `(∇_{id}𝐀)_q(x) = a₀⁻¹(𝐀_{q₂}(x + a₀e_{q₁}) − 𝐀_{q₂}(x))`. -/
def gradL (q : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat :=
  (aC S)⁻¹ • (evL S q.2 (x + unit (SequenceAverages.N0 S) q.1) - evL S q.2 x)

omit [NeZero N] in
theorem gradL_apply (q : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    gradL S q x A = Transports.gradU (aC S) (fun _ _ => 1) A q x := by
  simp only [gradL, evL, smul_apply, sub_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply, Transports.gradU, Dfw,
    Ad_one]

/-- **`‖𝐀‖_X`**, the largest of the first three numbers of `eq:shift-domain` on `X` at scale `j`, at the trivial gauge
field. -/
def xNormF (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β : ℝ) (A : Form1 N (SequenceAverages.N0 S)) : ℝ :=
  max (max (sp S.L S.k j * sup1On S X A) (sp S.L S.k j ^ 2 * supGradOn S X (fun _ _ => 1) A))
    (sp S.L S.k j ^ 2 * holderGradOn S X j (fun _ _ => 1) β A)

/-- The bonds of `X`. -/
abbrev XIdx1 (X : Set (Tor (ellT S.L S.mT))) :=
  {q : Fin 4 × Site (SequenceAverages.N0 S) // q.2 ∈ bondsOf (fineSet S X) q.1}

/-- The plaquettes of `X`. -/
abbrev XIdx2 (X : Set (Tor (ellT S.L S.mT))) :=
  {q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) // PlaqIn (fineSet S X) q.1 q.2.1 q.2.2}

/-- The terms of the Hölder number of the gradient on `X` at scale `j`. -/
abbrev XIdx3 (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) :=
  {t : (Fin 4 × Fin 4) × Site (SequenceAverages.N0 S) × Site (SequenceAverages.N0 S) ×
      List (Bond (SequenceAverages.N0 S)) //
    pairBox S (squareOffsets t.1.1 t.1.2) (squareOffsets_nonempty _ _) t.2.1 t.2.2.1 ⊆ X ∧ t.2.1 ≠ t.2.2.1 ∧
      Blocks.d1 t.2.1 t.2.2.1 ≤ S.L ^ j ∧ Transports.IsShortest t.2.1 t.2.2.1 t.2.2.2}

/-- The weight of a term of the Hölder number. -/
def holderWeight (j : ℕ) (β : ℝ) (x x' : Site (SequenceAverages.N0 S)) : ℝ :=
  sp S.L S.k j ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β)

/-- **The linear maps of `‖·‖_X`.** -/
def xNormL (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β : ℝ) :
    XIdx1 S X ⊕ XIdx2 S X ⊕ XIdx3 S X j → Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat :=
  Sum.elim (fun q => ((sp S.L S.k j : ℝ) : ℂ) • evL S q.1.1 q.1.2)
    (Sum.elim (fun q => ((sp S.L S.k j ^ 2 : ℝ) : ℂ) • gradL S (q.1.1, q.1.2.1) q.1.2.2)
      (fun t => ((holderWeight S j β t.1.2.1 t.1.2.2.1 : ℝ) : ℂ) • (gradL S t.1.1 t.1.2.2.1 - gradL S t.1.1 t.1.2.1)))

omit [NeZero N] in
theorem xNormF_nonneg (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β : ℝ) (A : Form1 N (SequenceAverages.N0 S)) :
    0 ≤ xNormF S X j β A := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  exact le_max_of_le_left (le_max_of_le_left (mul_nonneg hsp.le (supOn_nonneg fun _ => norm_nonneg _)))

omit [NeZero N] in
/-- **`‖·‖_X` is the supremum of the norms of the maps `xNormL`.** -/
theorem xNormF_isSupOf (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β : ℝ) :
    IsSupOf (xNormL (N := N) S X j β) (xNormF (N := N) S X j β) := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsp2 : 0 < sp S.L S.k j ^ 2 := by positivity
  have hhol : Config.hol (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) = fun _ => 1 :=
    funext fun γ => RelativeAverage.hol_oneC γ
  refine ⟨fun A k => ?_, fun A γ hγ hk => ?_⟩
  · rcases k with q | q | t
    · simp only [xNormL, Sum.elim_inl, smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hsp.le]
      refine le_trans ?_ (le_max_of_le_left (le_max_left _ _))
      exact mul_le_mul_of_nonneg_left (le_supOn (f := fun q : Fin 4 × Site (SequenceAverages.N0 S) => ‖A q.1 q.2‖)
        q.2) hsp.le
    · simp only [xNormL, Sum.elim_inr, Sum.elim_inl, smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hsp2.le, gradL_apply]
      refine le_trans ?_ (le_max_of_le_left (le_max_right _ _))
      exact mul_le_mul_of_nonneg_left (le_supOn (f := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
        ‖Transports.gradU (aC S) (fun _ _ => 1) A (q.1, q.2.1) q.2.2‖) q.2) hsp2.le
    · obtain ⟨⟨i, x, x', γ'⟩, hP, hne, hd, hγ'⟩ := t
      have hw0 : 0 ≤ holderWeight S j β x x' := by unfold holderWeight; positivity
      simp only [xNormL, Sum.elim_inr, smul_apply, sub_apply, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hw0, gradL_apply]
      refine le_trans ?_ (le_max_right _ _)
      have h := (holderNormOn_le_iff (L := S.L) (j := j) (U := (fun _ _ => (1 : Matˣ)))
        (β := β) (f := Transports.gradU (aC S) (fun _ _ => 1) A)
        (P := fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X)
        (holderNormOn_nonneg)).1 le_rfl i x x' γ' hP hne hd hγ'
      rw [hhol, Ad_one] at h
      unfold holderWeight
      calc sp S.L S.k j ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
            ‖Transports.gradU (aC S) (fun _ _ => 1) A i x' - Transports.gradU (aC S) (fun _ _ => 1) A i x‖ =
          sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
            ‖Transports.gradU (aC S) (fun _ _ => 1) A i x' - Transports.gradU (aC S) (fun _ _ => 1) A i x‖) := by
            ring
        _ ≤ sp S.L S.k j ^ 2 * holderGradOn S X j (fun _ _ => 1) β A :=
            mul_le_mul_of_nonneg_left h hsp2.le
  · refine max_le (max_le ?_ ?_) ?_
    · rw [mul_comm, ← le_div_iff₀ hsp]
      refine (supOn_le_iff (div_nonneg hγ hsp.le)).2 fun q hq => ?_
      have h := hk (Sum.inl ⟨q, hq⟩)
      simp only [xNormL, Sum.elim_inl, smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hsp.le] at h
      rw [le_div_iff₀ hsp, mul_comm]
      exact h
    · rw [mul_comm, ← le_div_iff₀ hsp2]
      refine (supOn_le_iff (div_nonneg hγ hsp2.le)).2 fun q hq => ?_
      have h := hk (Sum.inr (Sum.inl ⟨q, hq⟩))
      simp only [xNormL, Sum.elim_inr, Sum.elim_inl, smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hsp2.le, gradL_apply] at h
      rw [le_div_iff₀ hsp2, mul_comm]
      exact h
    · rw [mul_comm, ← le_div_iff₀ hsp2]
      refine (holderNormOn_le_iff (div_nonneg hγ hsp2.le)).2 fun i x x' γ' hP hne hd hγ' => ?_
      have h := hk (Sum.inr (Sum.inr ⟨⟨i, x, x', γ'⟩, hP, hne, hd, hγ'⟩))
      have hw0 : 0 ≤ holderWeight S j β x x' := by unfold holderWeight; positivity
      simp only [xNormL, Sum.elim_inr, smul_apply, sub_apply, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hw0, gradL_apply] at h
      unfold holderWeight at h
      rw [hhol, Ad_one, le_div_iff₀ hsp2]
      calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
            ‖Transports.gradU (aC S) (fun _ _ => 1) A i x' - Transports.gradU (aC S) (fun _ _ => 1) A i x‖ *
            sp S.L S.k j ^ 2 =
          sp S.L S.k j ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
            ‖Transports.gradU (aC S) (fun _ _ => 1) A i x' - Transports.gradU (aC S) (fun _ _ => 1) A i x‖ := by
            ring
        _ ≤ γ := h

omit [NeZero N] in
/-- `‖𝐀‖_X ⩽ h` gives the three bounds of `FieldBounds`. -/
theorem fieldBounds_of_xNormF {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {β h : ℝ}
    {A : Form1 N (SequenceAverages.N0 S)} (hA : xNormF S X j β A ≤ h) :
    FieldBounds S X j (fun _ _ => 1) β h A :=
  ⟨(le_max_of_le_left (le_max_left _ _)).trans hA, (le_max_of_le_left (le_max_right _ _)).trans hA,
    (le_max_right _ _).trans hA⟩

variable {S}

/-- **`𝐀 ↦ 𝐀`** from the `𝔤^c`-valued forms to the forms, a continuous linear map. -/
def liftFormL (hG : G.LieInput) :
    (Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  ContinuousLinearMap.pi fun μ => ContinuousLinearMap.pi fun x => (G.lieCSubmodule hG).subtypeL.comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => G.lieCSubmodule hG) x).comp
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) μ))

omit [NeZero N] in
theorem liftFormL_apply (hG : G.LieInput) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    liftFormL hG A = liftForm hG A := rfl

section
variable {E F G' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G'] [NormedSpace ℂ G']

/-- A supremum of norms of linear maps, composed with a linear map. -/
theorem IsSupOf.comp {ι : Type*} {L : ι → F →L[ℂ] G'} {q : F → ℝ} (hq : IsSupOf L q) (T : E →L[ℂ] F) :
    IsSupOf (fun k => (L k).comp T) (q ∘ T) :=
  ⟨fun x k => hq.1 (T x) k, fun x γ hγ h => hq.2 (T x) γ hγ h⟩

end

/-- **`‖𝐀‖_X` on the `𝔤^c`-valued forms.** -/
def xNorm (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β : ℝ)
    (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) : ℝ :=
  xNormF S X j β (liftFormL hG A)

omit [NeZero N] in
theorem xNorm_isSupOf (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β : ℝ) :
    IsSupOf (fun k => (xNormL S X j β k).comp (liftFormL hG)) (xNorm hG X j β) :=
  (xNormF_isSupOf S X j β).comp (liftFormL hG)

end RetainedSmallField
end CoreLean

end
