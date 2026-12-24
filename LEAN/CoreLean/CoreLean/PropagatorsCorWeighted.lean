module

public import CoreLean.ConcreteAverageWeighted
public import CoreLean.PropagatorsCorComplete

@[expose] public section

/-! Weighted order of the concrete retained vector Green operator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds VecUnits
  SequenceAverages SequenceOperators SequenceIndex BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a₀" => SequenceAverages.a0 S
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "Gv[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)

private def vectorSiteScale (s : Fine → ℝ) : Module.End ℂ Form where
  toFun := fun A i x => (s x : ℂ) • A i x
  map_add' A B := by funext i x; simp [smul_add]
  map_smul' c A := by
    funext i x
    exact smul_comm (s x : ℂ) c (A i x)

private lemma vectorSiteScale_apply (s : Fine → ℝ) (A : Form) (i : Fin 4) (x : Fine) :
    vectorSiteScale s A i x = (s x : ℂ) • A i x := rfl

private lemma vectorSiteScale_norm (s : Fine → ℝ) (hs : ∀ x, 0 ≤ s x)
    (A : Form) (i : Fin 4) (x : Fine) :
    ‖vectorSiteScale s A i x‖ = s x * ‖A i x‖ := by
  rw [vectorSiteScale_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hs x)]
-- Conjugate the physical spacings before using the existing block summation.
/-- The actual vector Green operator maps weighted sources of order
minus three to values of order minus one. -/
theorem retained_vector_green_weighted_of_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c : ℝ} (hB₀ : 0 ≤ B₀) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hρr : ρ ≤ r / 4)
    (hScale : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ r / 2)
    (hSum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(r / 4 * dB S y z)) ≤ c)
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (p : Bp S) (A : Form) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ i x, fineAveragingWeight S ρ 3 p x * ‖A i x‖ ≤ M) (i : Fin 4) (x : Fine) :
    fineAveragingWeight S ρ 1 p x * ‖Gv[hG,V,ΩD] A i x‖ ≤
      (B₀ * (S.L : ℝ)^3 * c) * M := by
  let sp := vectorBlockSpacing S
  let C := B₀ * (S.L : ℝ)^3
  let scaleIn : Module.End ℂ Form := vectorSiteScale (fun x => (sp x ^ 3)⁻¹)
  let scaleOut : Module.End ℂ Form := vectorSiteScale sp
  let T := scaleOut * Gv[hG,V,ΩD] * scaleIn
  have hC : 0 ≤ C := mul_nonneg hB₀ (pow_nonneg (Nat.cast_nonneg _) _)
  have hsp (x : Fine) : 0 < sp x := vectorBlockSpacing_pos S x
  let center (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hCenter (x : Fine) : sp x = a₀ * aB S (center x) := by
    simp only [sp, vectorBlockSpacing, aB, center, sc_bc]
  have hRow (p : Bp S) (J : Form) (M : ℝ)
      (hJ : ∀ i z, ‖J i z‖ ≤ M) (hSupp : ∀ i z, bc S.toDomSeq z ≠ p.1 → J i z = 0)
      (i : Fin 4) (x : Fine) :
      ‖T J i x‖ ≤ C * Real.exp (-(r / 2 * S.dF (bc S.toDomSeq x) p.1)) * M := by
    have hm : 0 ≤ M := (norm_nonneg (J i x)).trans (hJ i x)
    let y := center x
    let s := a₀ * aB S p
    have hs : 0 < s := mul_pos (a0_pos S) (aB_pos S p)
    let J' := scaleIn J
    have hJ' (i : Fin 4) (z : Fine) : ‖J' i z‖ ≤ (s^3)⁻¹ * M := by
      dsimp only [J', scaleIn]
      rw [vectorSiteScale_norm _ (fun t => inv_nonneg.mpr (pow_nonneg (hsp t).le _))]
      by_cases hz : bc S.toDomSeq z = p.1
      · have hpz : center z = p := Subtype.ext hz
        have hh : sp z = s := by simpa only [hpz] using hCenter z
        rw [hh]
        exact mul_le_mul_of_nonneg_left (hJ i z) (inv_nonneg.mpr (pow_nonneg hs.le _))
      · rw [hSupp i z hz, norm_zero, mul_zero]
        exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _)) hm
    have hSupp' : SuppIn (↑block[p] : Set Fine) J' := by
      intro i z hz
      change z ∉ block[p] at hz
      have hb : bc S.toDomSeq z ≠ p.1 := fun h => hz (by simpa only [h] using mem_blk_bc S z)
      simp [J', scaleIn, vectorSiteScale_apply, hSupp i z hb]
    have hValue := (hP.pointwise y p x (mem_blk_bc S x) false i 0 J' ((s^3)⁻¹ * M)
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _)) hm) hJ' hSupp').1
    have hScaled : ‖T J i x‖ ≤
        (sp x) * (B₀ * Real.exp (-(r * dB S y p)) * ((sp x)^2 * ((s^3)⁻¹ * M))) := by
      change ‖vectorSiteScale sp (Gv[hG,V,ΩD] J') i x‖ ≤ _
      rw [vectorSiteScale_norm sp (fun z => (hsp z).le)]
      exact mul_le_mul_of_nonneg_left (by simpa only [hCenter x] using hValue) (hsp x).le
    let d := dB S y p
    let q := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    have hRatio : sp x / s ≤ (S.L : ℝ) * Real.exp (q * d) := by
      calc
        _ = aB S y * (aB S p)⁻¹ := by
          rw [hCenter]
          dsimp only [y, s]
          field_simp [(a0_pos S).ne', (aB_pos S p).ne']
        _ ≤ aB S y * ((S.L : ℝ) * (aB S y)⁻¹ * Real.exp (q * d)) :=
          mul_le_mul_of_nonneg_left (aB_dn S y p) (aB_pos S y).le
        _ = _ := by
          field_simp [(aB_pos S y).ne']
    have hRatio₃ := pow_le_pow_left₀ (div_nonneg (hsp x).le hs.le) hRatio 3
    have hExp : Real.exp (q * d)^3 * Real.exp (-(r * d)) ≤ Real.exp (-(r / 2 * d)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_right hScale (dB_nonneg S y p)
        change 3 * q * d ≤ r / 2 * d at hh
        norm_num
        nlinarith only [hh])
    refine hScaled.trans ?_
    calc
      _ = B₀ * (sp x / s)^3 * Real.exp (-(r * d)) * M := by
        dsimp only [d]
        rw [div_pow]
        ring
      _ ≤ B₀ * ((S.L : ℝ) * Real.exp (q * d))^3 * Real.exp (-(r * d)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRatio₃ hB₀) (Real.exp_pos _).le) hm
      _ = C * (Real.exp (q * d)^3 * Real.exp (-(r * d))) * M := by
        dsimp only [C]
        rw [mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hC) hm
  let J := vectorSiteScale (fun x => sp x ^ 3) A
  have hJ (i : Fin 4) (x : Fine) :
      ‖J i x‖ ≤ M * Real.exp (-(ρ * S.dF (bc S.toDomSeq x) p.1)) := by
    let e := Real.exp (ρ * S.dF (bc S.toDomSeq x) p.1)
    have he : 0 < e := Real.exp_pos _
    have ho := hA i x
    change e * (sp x ^ (3 : ℝ)) * ‖A i x‖ ≤ M at ho
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ho
    dsimp only [J]
    rw [vectorSiteScale_norm _ (fun z => pow_nonneg (hsp z).le _), Real.exp_neg]
    have h := mul_le_mul_of_nonneg_left ho (inv_nonneg.mpr he.le)
    change _ ≤ M * e⁻¹
    convert h using 1
    · field_simp [he.ne']
    · ring
  have hsum : ∀ y : Bp S, ∑ z, Real.exp (-(r / 2 / 2 * dB S y z)) ≤ c := by
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hSum
  have hστ : ρ ≤ r / 2 / 2 := by rw [div_div]; norm_num; exact hρr
  have hOut := vector_operator_weighted_profile S T hC (div_nonneg hr (by norm_num)) hρ hστ hsum hRow p J hM hJ i x
  have hCancel : scaleIn J = A := by
    funext j z
    dsimp only [scaleIn, J]
    rw [vectorSiteScale_apply, vectorSiteScale_apply, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_ne_zero _ (hsp z).ne'), Complex.ofReal_one, one_smul]
  change ‖scaleOut (Gv[hG,V,ΩD] (scaleIn J)) i x‖ ≤ _ at hOut
  rw [hCancel, vectorSiteScale_norm sp (fun z => (hsp z).le)] at hOut
  have hExp : 0 ≤ Real.exp (ρ * S.dF (bc S.toDomSeq x) p.1) := (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left hOut hExp
  rw [Real.exp_neg] at h
  change Real.exp (ρ * S.dF (bc S.toDomSeq x) p.1) * sp x ^ (1 : ℝ) * ‖Gv[hG,V,ΩD] A i x‖ ≤ _
  rw [Real.rpow_one]
  convert h using 1
  · ring
  · dsimp only [C]
    field_simp [Real.exp_ne_zero]
    <;> ring


/-- Decay of the concrete scaled layer matrix formed with the retained
vector Green operator. The row estimate is the supported averaging
kernel bound at the same configuration. -/
theorem retained_scaled_layer_green_entry_le {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β₀ ε B₀ Bβ B'₀ B'β K : ℝ} (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hK : 0 ≤ K)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSpacing : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ r / 2)
    (hSum : (S.toContSeq).r1 1 (r / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hRow : ∀ (A : Form) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (c p : LBond S) (Z : Mat) :
    let B := B₀ * (S.L : ℝ)^3 * (S.toContSeq).c1 1 (r / 4)
    ‖scaledLayerAverageGreenEntry S V (Gv[hG,V,ΩD]) c p Z‖ ≤
      (192 * (N : ℝ) * K^2 * averagingWeightLoss S (r / 8)^2 * B) *
        Real.exp (-(r / 8 * S.dF (bc S.toDomSeq (initialFine S c))
          (bc S.toDomSeq (initialFine S p)))) * ‖Z‖ := by
  intro B
  have hSum' (y : Bp S) := sum_dB_le S (show 0 < r / 4 by positivity) hSum y
  have hSq : 0 ≤ (S.toContSeq).c1 1 (r / 4) :=
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
      (hSum' ⟨bc S.toDomSeq (initialFine S p), bc_mem_detB S (initialFine S p)⟩)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hB₀ (pow_nonneg (Nat.cast_nonneg _) _)) hSq
  refine scaledLayerAverageGreenEntry_le S V (Gv[hG,V,ΩD]) hK hB (show 0 ≤ r / 8 by positivity)
    hRM hRow ?_ c p Z
  intro y A M hM hA i x
  exact retained_vector_green_weighted_of_pointwise hG hB₀ hr.le
    (by positivity : 0 ≤ r / 8) (by linarith : r / 8 ≤ r / 4) hSpacing hSum' hP y A M hM hA i x


end

end CoreLean.WalkLocal
