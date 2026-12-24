module

public import CoreLean.PropagatorsCorVectorPlainWeighted

@[expose] public section

/-! The weighted field-and-gradient norm for the first-order correction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages VecUnits
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "spacing[" p "]" => (a₀ * aB S p)
local notation "weight[" ρ "," p "," z "]" => Real.exp (ρ * dB S p z)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

abbrev FieldSample (S : SeqDom) :=
  ((Σ p : Bp S, {x : Site (SequenceAverages.N0 S) // x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1}) ×
    Fin 4) × Option (Bool × Fin 4)

def fieldSampleNonempty (S : SeqDom) : (Finset.univ : Finset (FieldSample S)).Nonempty := by
  let p : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  exact ⟨((⟨p, ⟨0, mem_blk_bc S 0⟩⟩, 0), none), Finset.mem_univ _⟩

def weightedFieldSample (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ) (base : Bp S)
    (o : FieldSample S) : Forms →ₗ[ℂ] Mat :=
  let p := o.1.1.1
  let i := o.1.2
  let x := o.1.1.2.1
  let ev : Forms →ₗ[ℂ] Mat := (LinearMap.proj x).comp (LinearMap.proj i : Forms →ₗ[ℂ] (Fine → Mat))
  match o.2 with
  | none => ((weight[ρ,p,base] * spacing[p] : ℝ) : ℂ) • ev
  | some (b, κ) => ((weight[ρ,p,base] * spacing[p]^2 : ℝ) : ℂ) •
      (ev.comp (vectorSignedDiff b (a₀ : ℂ) V κ))

/-- Maximum of the weighted field values and both signed physical
first derivatives on the determining blocks. -/
def dirichletWeightedFieldNorm (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (base : Bp S) (A : Forms) : ℝ :=
  Finset.univ.sup' (fieldSampleNonempty S) fun o => ‖weightedFieldSample V ρ base o A‖

private theorem norm_weightedFieldSample_value (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (base p : Bp S) (x : {x : Fine // x ∈ block[p]}) (i : Fin 4) (A : Forms) :
    ‖weightedFieldSample V ρ base ((⟨p,x⟩, i), none) A‖ =
      weight[ρ,p,base] * spacing[p] * ‖A i x.1‖ := by
  change ‖((weight[ρ,p,base] * spacing[p] : ℝ) : ℂ) • A i x.1‖ = _
  rw [norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (a0_pos S).le (aB_pos S p).le))]

private theorem norm_weightedFieldSample_gradient (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (base p : Bp S) (x : {x : Fine // x ∈ block[p]}) (i : Fin 4) (b : Bool) (κ : Fin 4) (A : Forms) :
    ‖weightedFieldSample V ρ base ((⟨p,x⟩, i), some (b, κ)) A‖ =
      weight[ρ,p,base] * spacing[p]^2 * ‖vectorSignedDiff b (a₀ : ℂ) V κ A i x.1‖ := by
  change ‖((weight[ρ,p,base] * spacing[p]^2 : ℝ) : ℂ) • vectorSignedDiff b (a₀ : ℂ) V κ A i x.1‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]

private theorem norm_weightedFieldSample_le (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (base : Bp S) (A : Forms) (o : FieldSample S) :
    ‖weightedFieldSample V ρ base o A‖ ≤ dirichletWeightedFieldNorm V ρ base A :=
  Finset.le_sup' (f := fun q => ‖weightedFieldSample V ρ base q A‖) (Finset.mem_univ o)

/-- The weighted field norm is bounded exactly when both component
bounds hold at every site of every determining block. -/
theorem dirichletWeightedFieldNorm_le_iff (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (base : Bp S) (A : Forms) {M : ℝ} :
    dirichletWeightedFieldNorm V ρ base A ≤ M ↔
      (∀ (p : Bp S) i x, x ∈ block[p] → weight[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ M) ∧
      (∀ (p : Bp S) b i κ x, x ∈ block[p] →
        weight[ρ,p,base] * spacing[p]^2 * ‖vectorSignedDiff b (a₀ : ℂ) V κ A i x‖ ≤ M) := by
  constructor
  · intro h
    refine ⟨fun p i x hx => ?_, fun p b i κ x hx => ?_⟩
    · rw [← norm_weightedFieldSample_value V ρ base p ⟨x,hx⟩ i A]
      exact (norm_weightedFieldSample_le V ρ base A _).trans h
    · rw [← norm_weightedFieldSample_gradient V ρ base p ⟨x,hx⟩ i b κ A]
      exact (norm_weightedFieldSample_le V ρ base A _).trans h
  · rintro ⟨hv, hd⟩
    apply Finset.sup'_le
    intro o _
    rcases o with ⟨⟨⟨p, x⟩, i⟩, q⟩
    rcases q with _ | ⟨b, κ⟩
    · rw [norm_weightedFieldSample_value]
      exact hv p i x.1 x.2
    · rw [norm_weightedFieldSample_gradient]
      exact hd p b i κ x.1 x.2

theorem dirichletWeightedFieldNorm_nonneg (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (base : Bp S) (A : Forms) : 0 ≤ dirichletWeightedFieldNorm V ρ base A := by
  obtain ⟨o, _⟩ := fieldSampleNonempty S
  exact (norm_nonneg _).trans (norm_weightedFieldSample_le V ρ base A o)

theorem eq_zero_of_dirichletWeightedFieldNorm_eq_zero (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (base : Bp S) (A : Forms) (h : dirichletWeightedFieldNorm V ρ base A = 0) : A = 0 := by
  have hv := ((dirichletWeightedFieldNorm_le_iff V ρ base A).mp h.le).1
  funext i x
  let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hs : 0 < weight[ρ,p,base] * spacing[p] := mul_pos (Real.exp_pos _) (mul_pos (a0_pos S) (aB_pos S p))
  have hh := hv p i x (mem_blk_bc S x)
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh hs)

theorem dirichletWeightedFieldNorm_add_le (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (base : Bp S) (A B : Forms) :
    dirichletWeightedFieldNorm V ρ base (A + B) ≤
      dirichletWeightedFieldNorm V ρ base A + dirichletWeightedFieldNorm V ρ base B := by
  apply Finset.sup'_le
  intro o _
  rw [map_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_weightedFieldSample_le V ρ base A o) (norm_weightedFieldSample_le V ρ base B o))

/-- The ordinary uniform norm is controlled by the weighted field norm
and the positive fine spacing. -/
theorem norm_le_dirichletWeightedFieldNorm_div_spacing (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (base : Bp S) (A : Forms) :
    ‖A‖ ≤ dirichletWeightedFieldNorm V ρ base A / a₀ := by
  let M := dirichletWeightedFieldNorm V ρ base A
  have hM : 0 ≤ M := dirichletWeightedFieldNorm_nonneg V ρ base A
  have ha : 0 < a₀ := a0_pos S
  have hDiv : 0 ≤ M / a₀ := div_nonneg hM ha.le
  refine (pi_norm_le_iff_of_nonneg hDiv).mpr fun i => (pi_norm_le_iff_of_nonneg hDiv).mpr fun x => ?_
  let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hSp : a₀ ≤ spacing[p] := le_mul_of_one_le_right ha.le (one_le_pow₀ hL)
  have hW : 1 ≤ weight[ρ,p,base] := Real.one_le_exp_iff.mpr (mul_nonneg hρ (dB_nonneg S p base))
  apply (le_div_iff₀ ha).mpr
  calc
    _ ≤ ‖A i x‖ * spacing[p] := mul_le_mul_of_nonneg_left hSp (norm_nonneg _)
    _ = spacing[p] * ‖A i x‖ := by ring
    _ ≤ weight[ρ,p,base] * (spacing[p] * ‖A i x‖) :=
      le_mul_of_one_le_left (mul_nonneg (ha.le.trans hSp) (norm_nonneg _)) hW
    _ = weight[ρ,p,base] * spacing[p] * ‖A i x‖ := by ring
    _ ≤ _ := ((dirichletWeightedFieldNorm_le_iff V ρ base A).mp le_rfl).1 p i x (mem_blk_bc S x)

end

end CoreLean.WalkLocal
