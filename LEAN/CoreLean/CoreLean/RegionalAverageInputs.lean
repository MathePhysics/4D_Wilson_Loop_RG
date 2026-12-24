module

public import CoreLean.RegionalAverageFluctuation

@[expose] public section

/-! Passing the fine row bounds to the multiscale averaging chart. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks RegularAverages AxialStraightLattice
  BoxGeometry LatticePaths RelativeAverage SequenceOperators BlockHolonomies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "h[" S "]" => SequenceAverages.hS S
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Form[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "base[" S "," j "," hy "]" =>
  LevelsBridge.baseOf (h[S]) (SeqDom.mT S) (SeqDom.k S) (c0Of S hy) j

private theorem regional_plaquette_scale_at_row (S : SeqDom) {j : ℕ} (hj : 0 < j) (e : ℝ) :
    e / ((S.L : ℝ)^(j-1))^2 = ((S.L : ℝ)^2*e) * regionalPlaquetteScale (h[S])^j := by
  have hj' : j-1+1 = j := by omega
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hScale : regionalPlaquetteScale (h[S]) = (((S.L : ℝ)^2)⁻¹) := by
    unfold regionalPlaquetteScale
    rw [Lr_hS S]
  have hPow : (S.L : ℝ)^j = (S.L : ℝ)^(j-1)*(S.L : ℝ) := by rw [← pow_succ,hj']
  have hSq : ((S.L : ℝ)^2)^j = ((S.L : ℝ)^j)^2 := pow_right_comm _ _ _
  rw [hScale,inv_pow,hSq,hPow,mul_pow]
  field_simp [hL.ne']

/-- The scaled fine plaquette bound on the previous layer supplies
the exact initial curvature for a positive-scale averaging row. -/
theorem regionalScaledPlaquettes_of_row_region (S : SeqDom)
    {j : ℕ} (hj : 0 < j) (y : Fine[S]) (μ : Fin 4) (U : Cfg[S])
    (D : Set (Fine[S])) (e : ℝ)
    (hRegion : ∀ z, Rg (h[S]) j μ 0 z →
      (y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))) ∈ D)
    (hP : PlaqBoundHS U D (e / ((S.L : ℝ)^(j-1))^2)) :
    RegionalScaledPlaquettes S j y μ U ((S.L : ℝ)^2*e) := by
  intro i k z _ h₀ h₁ h₂ h₃
  rw [← regional_plaquette_scale_at_row S hj e]
  apply hP i k
  refine ⟨hRegion z h₀,?_,?_,?_⟩
  · simpa only [cast_add_single1] using hRegion _ h₁
  · simpa only [cast_add_single1] using hRegion _ h₂
  · simpa only [cast_add_single1] using hRegion _ h₃

/-- The actual perturbed field lies in a bounded-variation family with
the prescribed reference on the fine averaging row. -/
theorem regional_fine_moves_family (G : GaugeGroup N)
    (S : SeqDom) {j : ℕ} (hj : 0 < j) (y : Fine[S]) (hy : InLat S.L j y) (μ : Fin 4)
    (D : Set (Fine[S])) (U₀ U : Cfg[S]) (A : Form[S]) {α : ℝ} (hα : 0 ≤ α)
    (hA : ∀ i x, A i x ∈ G.lieC)
    (hVal : ∀ i x, x ∈ bondsOf D i → x ∈ S.toDomSeq.Ω (j-1) →
      x + unit _ i ∈ S.toDomSeq.Ω (j-1) →
      (S.L : ℝ)^(j-1) * ‖A i x‖ ≤ α)
    (hMove : ∀ i x, x ∈ bondsOf D i → U i x = AverageHolo.moveC U₀ A i x)
    (hRegion : ∀ z, Rg (h[S]) j μ 0 z →
      let x := y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
      x ∈ S.toDomSeq.Ω (j-1) ∧ x ∈ D) :
    ∃ (F : Form[S] → Cfg[S]) (X : Form[S]), F X = U ∧
      (∀ a, RegionalFineMoves S j μ (base[S,j,hy]) U₀ (F a) a) ∧
      (∀ i x, X i x ∈ G.lieC) ∧ ‖X‖ ≤ α*S.L*(((2*h[S]+1 : ℕ) : ℝ)^j)⁻¹ := by
  let L : ℝ := S.L
  let r := α*L*(L^j)⁻¹
  let X : Form[S] := fun i x => if ‖A i x‖ ≤ r then A i x else 0
  let E : Form[S] := A-X
  let F (a : Form[S]) : Cfg[S] := fun i x =>
    if x ∈ bondsOf D i then AverageHolo.moveC U₀ (a+E) i x else U i x
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hLr : (((2*h[S]+1 : ℕ) : ℝ)) = L := Lr_hS S
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg hα hL.le) (inv_nonneg.mpr (pow_nonneg hL.le _))
  have hr' : r = α/L^(j-1) := by
    have hj' : j-1+1 = j := by omega
    have hPow : L^j = L^(j-1)*L := by rw [← pow_succ,hj']
    dsimp only [r]
    rw [hPow]
    field_simp [hL.ne']
  have hX : ∀ i x, X i x ∈ G.lieC := by
    intro i x
    dsimp only [X]
    split_ifs
    · exact hA i x
    · exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hXr : ‖X‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr).2 fun i => (pi_norm_le_iff_of_nonneg hr).2 fun x => by
      dsimp only [X]
      split_ifs with hp
      · exact hp
      · simpa only [norm_zero] using hr
  have hXE : X+E = A := by dsimp only [E]; abel
  have hFX : F X = U := by
    funext i x
    dsimp only [F]
    rw [hXE]
    split_ifs with h
    · exact (hMove i x h).symm
    · rfl
  refine ⟨F,X,hFX,?_,hX,by rwa [hLr]⟩
  intro a i z hz
  rw [show (base[S,j,hy]) 0 = y from baseOf_zero S hy,img_zero]
  let x := y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
  have h₀ : Rg (h[S]) j μ 0 z := hz.2.1
  have h₁ : Rg (h[S]) j μ 0 (z + Pi.single i 1) := by
    simpa only [pow_zero,one_smul] using hz.2.2
  have hBd : x ∈ bondsOf D i :=
    ⟨(hRegion z h₀).2, by simpa only [x,cast_add_single1] using (hRegion _ h₁).2⟩
  have hSmall : ‖A i x‖ ≤ r := by
    rw [hr']
    have hNext : x + unit _ i ∈ S.toDomSeq.Ω (j-1) := by
      simpa only [x,cast_add_single1] using (hRegion _ h₁).1
    exact (le_div_iff₀ (pow_pos hL _)).2
      (by simpa only [mul_comm] using hVal i x hBd (hRegion z h₀).1 hNext)
  have hEX : E i x = 0 := by
    simp only [E,Pi.sub_apply,X,ite_eq_left hSmall,sub_self]
  change F a i x = AverageHolo.moveC U₀ a i x
  simp only [F,ite_eq_left hBd,AverageHolo.moveC,Pi.add_apply,hEX,add_zero]

end CoreLean.SFBounds

end
