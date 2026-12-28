module

public import CoreLean.WilsonLoop.Core.StepArgJoined
public import CoreLean.WilsonLoop.Core.StepPartSystems
public import CoreLean.WilsonLoop.Core.PartsBoundary

@[expose] public section

/-!
# The rotation and the boundary field of a step's argument

Core, the proof of `thm:step-density` ("The rotations and the boundary fields"): the parts of a new boundary term read the rotation `r` and the boundary field `h` through
the fields `Ad_{r(b_-)}^{-1}h(b)` and through the outer field. The bounds of a rotation and of a boundary field, `def:other-terms`(ii), give the conditions of the parts.

* `IsRotation.conj`, `IsBoundaryField.conj`: the bounds hold for the conjugates.
* `RepArgs.Represents.r_mem`, `.h_mem`, `.r_bound`, `.field_lt`: a representative of the normal form has its rotation in `G^c` with `‖Ad_r^{±1}‖ ≤ 1 + θ_l`, its boundary field in
  `𝔤^c`, and `‖Ad_r^{-1}h‖ < 2𝔡`.
* `norm_complexChange_le`, `RepArgs.norm_lif_outerFd_le`: the outer field is at most `B(φ + 5g⁻¹δ)`, for an outer variable of the size `φ`, a boundary field of the size
  `δ`, and a rotation with `‖Ad_r^{±1}‖ ≤ B`.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

section General

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {Y W : Finset (Site n)} {Sb : ℕ → Set (Fin 4 × Site n)}
  {r : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : Fin j → Form1 N n}

omit [NeZero n] in
/-- The bound of a rotation holds for the conjugate. -/
theorem AdBound.conj {w : (Matrix (Fin N) (Fin N) ℂ)ˣ} {c : ℝ} (hw : AdBound w c) : AdBound (conjU w) c := by
  have key : ∀ (v : (Matrix (Fin N) (Fin N) ℂ)ˣ) (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (conjU v) Z‖ = ‖Ad v Zᴴ‖ := fun v Z => by
    have e := Ad_conjU v Zᴴ
    rw [Matrix.conjTranspose_conjTranspose] at e
    rw [e, Matrix.l2_opNorm_conjTranspose]
  have hi : (conjU w)⁻¹ = conjU w⁻¹ := (conjU_inv w).symm
  intro Z
  have h1 := hw Zᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at h1
  rw [hi, key, key]
  exact h1

omit [NeZero n] in
theorem IsRotation.conj (hr : IsRotation G Ω ρ j Y r) : IsRotation G Ω ρ j Y fun x => conjU (r x) := fun x hx =>
  ⟨conjU_mem_complexified (hr x hx).1, fun i h1 h2 h3 h4 => ((hr x hx).2 i h1 h2 h3 h4).conj⟩

omit [NeZero n] in
theorem IsBoundaryField.conj (hh : IsBoundaryField G ρ j Sb h) : IsBoundaryField G ρ j Sb fun i μ x => (h i μ x)ᴴ := fun i μ x hx =>
  ⟨GaugeGroup.conjTranspose_mem_lieC (hh i μ x hx).1, by rw [Matrix.l2_opNorm_conjTranspose]; exact (hh i μ x hx).2⟩

variable [NeZero N] {a : ℂ} {x : RepArgs N n j} {t : BdArgs N n j Y} {Rb : Fin j → Set (Fin 4 × Site n)}

/-- The rotation of a representative of the normal form has its values in `G^c`. -/
theorem RepArgs.Represents.r_mem (hx : x.Represents G a W (t.normal W Rb)) (hr : IsRotation G Ω ρ j Y t.2.1) (y : Site n) : x.r y ∈ G.complexified := by
  rw [hx.eq_r]
  show (if y ∈ Y then t.2.1 y else 1) ∈ G.complexified
  split_ifs with hy
  · exact (hr y hy).1
  · exact G.complexified.one_mem

/-- The boundary field of a representative of the normal form has its values in `𝔤^c`. -/
theorem RepArgs.Represents.h_mem (hG : G.LieInput) (hx : x.Represents G a W (t.normal W Rb)) (hh : IsBoundaryField G ρ j Sb t.2.2) (hRb : ∀ i, Rb i ⊆ Sb (i + 1)) (i : Fin j) (μ : Fin 4)
    (y : Site n) : x.h i μ y ∈ G.lieC := by
  rw [hx.eq_h]
  show (if (μ, y) ∈ Rb i then t.2.2 i μ y else 0) ∈ G.lieC
  split_ifs with hy
  · exact (hh i μ y (hRb i hy)).1
  · exact (G.lieCSubmodule hG).zero_mem

/-- **The rotation of a representative of the normal form** satisfies `‖Ad_r^{±1}‖ ≤ 1 + θ_l` at the sites of the layer `l ≥ 1`, and with `l = 1` at the sites outside `Ω₁`. -/
theorem RepArgs.Represents.r_bound (hx : x.Represents G a W (t.normal W Rb)) (hρ : ρ.IsValid j) (hr : IsRotation G Ω ρ j Y t.2.1) {y : Site n} (hy : y ∈ Y) {l : ℕ}
    (h1 : 1 ≤ l) (h2 : l ≤ j) (h3 : y ∈ Ω l ∨ l = 1) (h4 : y ∉ Ω (l + 1)) : AdBound (x.r y) (1 + ρ.rotation l) := by
  have e : x.r y = t.2.1 y := (congrFun hx.eq_r y).trans (ite_eq_left hy)
  rw [e]
  refine ((hr y hy).2 l h1 h2 h3 h4).mono ?_
  have h5 : ρ.margin ≤ 1 := by rcases hρ.margin_eq with e | e <;> rw [e]; norm_num
  have h6 := hρ.rotation_mem l h1 h2
  have h7 : (2⁻¹ : ℝ) ^ (j - l) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h8 : 0 ≤ ρ.margin := by rcases hρ.margin_eq with e | e <;> rw [e] <;> norm_num
  have h9 : ρ.margin * ρ.rotation l * 2⁻¹ ^ (j - l) ≤ ρ.rotation l :=
    (mul_le_of_le_one_right (mul_nonneg h8 h6.1.le) h7).trans (mul_le_of_le_one_left h6.1.le h5)
  linarith only [h9]

/-- **The boundary field of a representative of the normal form**: `‖Ad_{r(b_-)}^{-1}h(b)‖ < 2𝔡_{i+1}`. The boundary field vanishes at the bonds at which the term does not read it. -/
theorem RepArgs.Represents.field_lt (hx : x.Represents G a W (t.normal W Rb)) (hρ : ρ.IsValid j) (hh : IsBoundaryField G ρ j Sb t.2.2) (hRb : ∀ i, Rb i ⊆ Sb (i + 1)) {i : Fin j}
    {e : Fin 4 × Site n} (hr : AdBound (x.r e.2) 2) : ‖x.field i e‖ < 2 * ρ.field (i + 1) := by
  by_cases he : e ∈ Rb i
  swap
  · have e1 : x.h i e.1 e.2 = 0 := (congrFun (congrFun (congrFun hx.eq_h i) e.1) e.2).trans (ite_eq_right he)
    have h10 := (hr (x.h i e.1 e.2)).2
    rw [e1, norm_zero, mul_zero] at h10
    show ‖Ad (x.r e.2)⁻¹ (x.h i e.1 e.2)‖ < _
    rw [e1]
    exact h10.trans_lt (mul_pos two_pos (hρ.field_mem (i + 1) (Nat.le_add_left 1 i) i.2).1)
  have e1 : x.h i e.1 e.2 = t.2.2 i e.1 e.2 := (congrFun (congrFun (congrFun hx.eq_h i) e.1) e.2).trans (ite_eq_left he)
  have h1 := (hh i e.1 e.2 (hRb i he)).2
  have h5 : ρ.margin ≤ 1 := by rcases hρ.margin_eq with e | e <;> rw [e]; norm_num
  have h6 := (hρ.field_mem (i + 1) (Nat.le_add_left 1 i) i.2).1
  have h7 : (2⁻¹ : ℝ) ^ (j - ((i : ℕ) + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h8 : ρ.margin * (2⁻¹ : ℝ) ^ (j - ((i : ℕ) + 1)) ≤ 1 := (mul_le_of_le_one_left (by positivity) h5).trans h7
  have h9 := mul_le_mul_of_nonneg_left h8 h6.le
  have h10 := (hr (x.h i e.1 e.2)).2
  show ‖Ad (x.r e.2)⁻¹ (x.h i e.1 e.2)‖ < _
  rw [e1] at h10 ⊢
  linarith only [h1, h9, h10]

end General

section Outer

universe v
variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type v} {g ϑ : ℝ} {Sc Tc : Set β} {b : β}

/-- **The size of the map `ψ_b(X; h)`** at a complex boundary field. -/
theorem norm_complexChange_le [NeZero N] (hg : 0 < g) {X : GaugeGroup.LieSpace hG} (hX : g * ‖GaugeGroup.LieSpace.val X‖ < 1 / 64) {h : Matrix (Fin N) (Fin N) ℂ} (hh : ‖h‖ ≤ 1 / 32) :
    ‖complexChange g ϑ Sc Tc b X h‖ ≤ ‖GaugeGroup.LieSpace.val X‖ + 5 * (g⁻¹ * ‖h‖) := by
  have h0 : 0 ≤ g⁻¹ * ‖h‖ := mul_nonneg (inv_nonneg.2 hg.le) (norm_nonneg _)
  unfold complexChange
  split_ifs
  · have h1 := norm_smul_val_lt hg hX
    have h2 := norm_weight_smul_le (g := g) (ϑ := ϑ) (Tb := Tc) (b := b) (X := X) (h := h)
    have h3 := norm_psi_sub_sub_le (h1.le.trans (by norm_num)) (h2.trans hh)
    set u := g • GaugeGroup.LieSpace.val X with hu
    set w := -(boundaryWeight g ϑ Tc b X • h) with hw
    have h4 : ‖w‖ * ‖u‖ ≤ ‖h‖ * (1 / 64) := mul_le_mul h2 h1.le (norm_nonneg _) (norm_nonneg _)
    have h5 : ‖CoreLean.psi u w‖ ≤ ‖u‖ + 5 * ‖h‖ := by
      have e : CoreLean.psi u w = (CoreLean.psi u w - u - w) + (u + w) := by abel
      rw [e]
      have h6 := norm_add_le (CoreLean.psi u w - u - w) (u + w)
      have h7 := norm_add_le u w
      linarith only [h2, h3, h4, h6, h7]
    have h6 : ‖u‖ = g * ‖GaugeGroup.LieSpace.val X‖ := by rw [hu, norm_smul, Real.norm_of_nonneg hg.le]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hg.le)]
    refine (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hg.le)).trans (le_of_eq ?_)
    rw [h6]
    field_simp
  · linarith only [h0]

variable [NeZero N] {n j : ℕ} [NeZero n] {i : Fin j} {F : ScaleForms N n} {e : Fin 4 × Site n} {x : RepArgs N n j}

/-- **The size of the outer field** at a bond. -/
theorem RepArgs.norm_outerAt_le (hg : 0 < g) (h : x.SmallAt hG g i F e) {B : ℝ} (hB : 0 ≤ B) (hr : AdBound (x.r e.2) B) :
    ‖x.outerAt hG g ϑ Sc Tc i F b e‖ ≤ B * (‖F (i + 1) e.1 e.2‖ + 5 * (g⁻¹ * ‖x.field i e‖)) := by
  have h1 := norm_complexChange_le (ϑ := ϑ) (Sc := Sc) (Tc := Tc) (b := b) hg h.X_le h.h_le.le
  rw [val_lieOf hG h.F_mem] at h1
  exact ((hr _).1).trans (mul_le_mul_of_nonneg_left h1 hB)

end Outer

section Bonds

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies
  WalkFamilies.ActStep

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j}
  {f : ScaleForms N (SequenceAverages.N0 (TT))} {x : RepArgs N (SequenceAverages.N0 (TT)) j}

/-- **The size of the outer field** on the bonds of the layers, for an outer variable of the size `φ` and a boundary field of the size `δ`. -/
theorem RepArgs.norm_lif_outerFd_le (hg : 0 < g) {φ δ : ℝ} (hφ : 0 ≤ φ) (hδ : 0 ≤ δ) (hsm : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b))
    {B : ℝ} (hB : 0 ≤ B) (hr : ∀ b ∈ Bo, AdBound (x.r (fineRec hmw hC b).2) B) (hF : ∀ b ∈ Bo, ‖f (i + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ ≤ φ)
    (hh : ∀ b ∈ Bo, ‖x.field i (fineRec hmw hC b)‖ ≤ δ) (c : LBond (TT)) : ‖A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ ≤ B * (φ + 5 * (g⁻¹ * δ)) := by
  have hg' := inv_nonneg.2 hg.le
  have h0 : 0 ≤ B * (φ + 5 * (g⁻¹ * δ)) := by positivity
  rcases lif_cases (N := N) A c with ⟨b, -, h1⟩ | h1
  · rw [h1]
    show ‖if b ∈ Bo then x.outerAt hG g ϑ Sc Tc i f b (fineRec hmw hC b) else 0‖ ≤ _
    split_ifs with hb
    · refine (RepArgs.norm_outerAt_le hg (hsm b hb) hB (hr b hb)).trans (mul_le_mul_of_nonneg_left ?_ hB)
      have h2 := mul_le_mul_of_nonneg_left (hh b hb) hg'
      linarith only [h2, hF b hb]
    · rw [norm_zero]; exact h0
  · rw [h1, norm_zero]; exact h0

end Bonds

end CoreLean.WilsonLoop

end
