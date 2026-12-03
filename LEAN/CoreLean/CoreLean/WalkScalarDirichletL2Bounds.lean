import CoreLean.WalkScalarDirichletUniformData
import CoreLean.WalkScalarDirichletTransposeL2
import CoreLean.WalkPhysicalBlockBounds
import CoreLean.WalkTransposeDistance

/-! The scalar block Hilbert–Schmidt bounds with output-spacing powers. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- The scalar block (L^2) profiles for the actual walks, with the
spacing powers taken at the output of the operator. -/
def ScalarWalkL2Claims (V : Config N (SequenceAverages.N0 S)) (C_w B δ_sf : ℝ) : Prop :=
  ∀ (q : Cube) (l : List Cube) (y p : Bp S) (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4)
    (f : Form), (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f x = 0) →
    ∀ Dω : ℝ, 0 ≤ Dω →
      let H := hCDir (N := N) S hM hR hD
      let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD V q)
      let Δ := DeltaS S.toDomSeq V (Wf S V)
      let v := WalksG.walkTerm Δ H G q l f
      let W := scalarDirichletWalkT hM hR hme heM hD V q l
      let P := (C_w / (S.L : ℝ) ^ S.mM) ^ l.length *
        Real.exp (-(δ_sf / 2 * Dω)) * nrm2 S f p
      (WalksG.IsLow (ptsB hM hR) (dB S) l y p Dω →
        nrm2 S v y ≤ B * aB S y ^ (2 : ℕ) * P ∧
        nrm2 S (Dd s V κ v) y ≤ B * aB S y * P ∧
        nrm2 S (Dd s V κ (Dd t V ν v)) y ≤ B * P ∧
        nrm2 S (Dd s V κ (WalksG.walkTerm Δ H G q l (Dd t V ν f))) y ≤ B * P) ∧
      (WalksG.IsLow (ptsB hM hR) (dB S) l p y Dω →
        nrm2 S (W (Dd s V κ f)) y ≤ B * aB S y * P ∧
        nrm2 S (W (Dd s V κ (Dd t V ν f))) y ≤ B * P)

set_option maxRecDepth 5500 in
set_option maxHeartbeats 6300000 in
/-- The shared step and rate give all six block (L^2) estimates.
The spacing comparison absorbs the source weight in the scalar chain. -/
theorem scalar_dirichlet_walk_plain_L2 (V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ C_w B δ_sf : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b,
      |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hC_w : 0 < C_w) (hB : 0 ≤ B) (hδ_sf : 0 ≤ δ_sf) (hδ_small : δ_sf ≤ dsf0 S / 8)
    (hData : RetainedScalarWalkData S hM hR hme heM hD V α)
    (hSpacing : ∀ y p : Bp S,
      aB S p ≤ S.L * Real.exp (δ_sf / 2 ^ (20 : ℕ) * dB S y p) * aB S y)
    (hStepI : scalarWalkInteriorL2Coeff S N (dsf0 S) C₁ C₂ * (S.L : ℝ) ^ S.mM *
      S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ C_w)
    (hStepL : scalarWalkLastL2Coeff S N (dsf0 S) C₁ C₂ * (S.L : ℝ) ^ S.mM *
      S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ C_w)
    (hValue : Csc S N * Real.exp (4 * dsf0 S) * S.L ≤ B)
    (hFirst : scalarWalkFirstL2Coeff S N (dsf0 S) C₁ * S.L ≤ B)
    (hSecondB : 2 * max 0 (KDDF S S N (dsf0 S) C₁ C₂) * (S.L : ℝ) ^ 2 * S.L ≤ B)
    (hSingle : scalarWalkSingleL2Coeff S N (dsf0 S) C₁ ≤ B) :
    ScalarWalkL2Claims hM hR hme heM hD V C_w B δ_sf := by
  classical
  intro q l y p s κ t ν f hf Dω hDω H G Δ v W P
  let δ := dsf0 S
  let ρ := 7 / 8 * δ / 2
  let r := δ_sf / 2
  let c := S.toContSeq.c1 (3 / 8) δ
  let M := (S.L : ℝ) ^ S.mM
  let b := (C_w / c) / M
  let n := nrm2 S f p
  have hn : 0 ≤ n := nrm2_nonneg _ _ _
  have hδ := dsf0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : (0 : ℝ) < S.toContSeq.L := by change (0 : ℝ) < S.L; exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hLpos _
  have hc : 0 < c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hb : 0 ≤ b := div_nonneg (div_nonneg hC_w.le hc.le) hM₀.le
  have hbI : scalarWalkInteriorL2Coeff S N δ C₁ C₂ ≤ b := (le_div_iff₀ hM₀).2 ((le_div_iff₀ hc).2 hStepI)
  have hbL : scalarWalkLastL2Coeff S N δ C₁ C₂ ≤ b := (le_div_iff₀ hM₀).2 ((le_div_iff₀ hc).2 hStepL)
  have hstep : b * c = C_w / M := by dsimp only [b]; field_simp [hc.ne', hM₀.ne']
  have hPow : 0 ≤ (C_w / M) ^ l.length := pow_nonneg (div_nonneg hC_w.le hM₀.le) _
  have hFrame q hq := (hData.cubes q hq).2.2
  have hsum (τ : ℝ) (hτ : 3 / 8 * δ ≤ τ) (z : Bp S) :
      ∑ w : Bp S, Real.exp (-(τ * dB S z w)) ≤ c :=
    (Finset.sum_le_sum fun w _ => Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right hτ (dB_nonneg S _ _)))).trans
      (hsum_inst38 S hData.summation_size z)
  have hsumF := hsum (δ / 2) (by dsimp only [δ]; linarith only [hδ])
  have hsumS := hsum ρ (by dsimp only [ρ, δ]; linarith only [hδ])
  have hrρ : r + δ_sf / 2 ^ (20 : ℕ) ≤ ρ := by
    dsimp only [r, ρ, δ]
    norm_num
    linarith only [hδ_small, hδ]
  have hρδ : ρ ≤ δ / 2 := by dsimp only [ρ, δ]; linarith only [hδ]
  have hrδ : r ≤ δ / 2 := (le_add_of_nonneg_right (div_nonneg hδ_sf (by norm_num))).trans (hrρ.trans hρδ)
  have hPi : 0 ≤ P := by dsimp only [P]; positivity
  have ha := (aB_pos S y).le
  have hFirstPos : 0 ≤ scalarWalkFirstL2Coeff S N δ C₁ := by
    unfold scalarWalkFirstL2Coeff Csc
    positivity
  have hFirst₀ : scalarWalkFirstL2Coeff S N δ C₁ ≤ B :=
    (le_mul_of_one_le_right hFirstPos hL).trans hFirst
  have hzero (z : Bp S) (hz : z ≠ p) : nrm2 S f z = 0 := by
    apply nrm2_eq_zero
    intro x hx
    exact hf x (fun he => hz (Subtype.ext ((bc_of_mem_blk S.toDomSeq z.2 hx).symm.trans
      (bc_of_mem_blk S.toDomSeq p.2 he))))
  have hall : Real.sqrt (∑ x, hs2 (f x)) = n := by
    dsimp only [n, nrm2]
    congr 1
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by rw [hf x hx]; simp [hs2, ntr])
  refine ⟨?_, ?_⟩
  · intro hLow
    let D := max Dω (dB S y p)
    let Ds (z : Bp S) := if z = p then D else 0
    have hLowD := WalksG.isLow_max (ptsB hM hR) (dB S) l y p hLow
      (WalksG.isLow_endpoint_distance (ptsB hM hR) (dB S) (fun p q t => S.dF_triangle p.1 q.1 t.1) l y p)
    have hLow' (z : Bp S) (_ : z ∈ ptsB hM hR (WalksG.lastCube q l)) :
        WalksG.IsLow (ptsB hM hR) (dB S) l y z (Ds z) := by
      by_cases hz : z = p
      · subst z
        simpa only [Ds, if_pos rfl] using hLowD
      · simp only [Ds, if_neg hz]
        exact WalksG.IsLow_nonpos _ _ (fun _ _ => S.dF_nonneg _ _) l y z le_rfl
    have hWeighted (τ : ℝ) (hτ : ρ ≤ τ) :
        (∑ z ∈ ptsB hM hR (WalksG.lastCube q l), Real.exp (-(τ * Ds z)) * scalarWalkBlockL2 S f z) ≤
          ((S.L : ℝ) * aB S y) * Real.exp (-(r * Dω)) * n := by
      by_cases hp : p ∈ ptsB hM hR (WalksG.lastCube q l)
      · rw [Finset.sum_eq_single_of_mem p hp (fun z _ hz => by
          simp only [scalarWalkBlockL2, hzero z hz, mul_zero])]
        simp only [Ds, if_pos rfl, scalarWalkBlockL2]
        change Real.exp (-(τ * D)) * (aB S p * n) ≤ _
        calc
          _ = (aB S p * Real.exp (-(τ * D))) * n := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (walk_weighted_source_spacing S hδ_sf hDω (hrρ.trans hτ) y p (hSpacing y p)) hn
      · rw [Finset.sum_eq_zero fun z hz => by
          simp only [scalarWalkBlockL2, hzero z (fun he => hp (he ▸ hz)), mul_zero]]
        positivity
    have hV := scalar_dirichlet_walk_value_L2 hM hR hme heM hD V hM₃ hδ hC₁ hLip hC₂ hSecond
      (fun q hq => ⟨(hFrame q hq).choose⟩) hb hbI hsumF q l y f Ds hLow'
    have hF := scalar_dirichlet_walk_first_L2 hM hR hme heM hD V hM₃ hδ hC₁ hLip hC₂ hSecond
      hFrame hb hbI hsumF s κ q l y f Ds hLow'
    have hS := scalar_dirichlet_walk_second_L2 hM hR hme heM hD V hM₃ hδ hC₁ hLip hC₂ hSecond
      hFrame hData.bond_hs hb hbI hsumS s κ t ν q l y f Ds hLow'
    refine ⟨?_, ?_, ?_, ?_⟩
    · change nrm2 S v y ≤ (Csc S N * Real.exp (4 * δ) * aB S y) * (b * c) ^ l.length * _ at hV
      rw [hstep] at hV
      have hc₀ : 0 ≤ Csc S N := by unfold Csc; positivity
      refine hV.trans ((mul_le_mul_of_nonneg_left (hWeighted _ hρδ) (by positivity)).trans ?_)
      change (Csc S N * Real.exp (4 * δ) * aB S y) * (C_w / M) ^ l.length *
        ((S.L * aB S y) * Real.exp (-(r * Dω)) * n) ≤ _
      calc
        _ = (Csc S N * Real.exp (4 * δ) * S.L) * (aB S y ^ (2 : ℕ) * P) := by
          dsimp only [P, M, r, n]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hValue (by positivity)).trans_eq (by ring)
    · change nrm2 S (Dd s V κ v) y ≤ scalarWalkFirstL2Coeff S N δ C₁ * (b * c) ^ l.length * _ at hF
      rw [hstep] at hF
      refine hF.trans ((mul_le_mul_of_nonneg_left (hWeighted _ hρδ) (by positivity)).trans ?_)
      calc
        _ = (scalarWalkFirstL2Coeff S N δ C₁ * S.L) * (aB S y * P) := by
          dsimp only [P, M, r, n]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hFirst (by positivity)).trans_eq (by ring)
    · change nrm2 S (Dd s V κ (Dd t V ν v)) y ≤
        (2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 / aB S y) * (b * c) ^ l.length * _ at hS
      rw [hstep] at hS
      have hc₀ : 0 ≤ 2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 / aB S y := by positivity
      refine hS.trans ((mul_le_mul_of_nonneg_left (hWeighted ρ le_rfl) (by positivity)).trans ?_)
      calc
        _ = (2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 * S.L) * P := by
          dsimp only [P, M, r, n]
          field_simp [(aB_pos S y).ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hSecondB hPi
    · induction l using List.reverseRecOn with
      | nil =>
        have hx := scalar_dirichlet_walk_empty_mixed_L2 hM hR hme heM hD V hM₃ hC₁ hLip
          hFrame s κ t ν q y p f hf
        refine hx.trans ?_
        rw [hall]
        have hD₀ : Dω ≤ dB S y p := hLow
        have hDecl : r * Dω ≤ δ * dB S y p :=
          (mul_le_mul_of_nonneg_right (hrδ.trans (by dsimp only [δ]; linarith only [hδ])) hDω).trans
            (mul_le_mul_of_nonneg_left hD₀ hδ.le)
        change _ ≤ B * ((C_w / M) ^ ([] : List Cube).length * Real.exp (-(r * Dω)) * n)
        simp only [List.length_nil, pow_zero, one_mul]
        exact (mul_le_mul (mul_le_mul hSingle (Real.exp_le_exp.2 (neg_le_neg hDecl))
          (Real.exp_pos _).le hB) le_rfl hn (by positivity)).trans_eq (by ring)
      | append_singleton l qn _ =>
        have hx := scalar_dirichlet_walk_mixed_L2 hM hR hme heM hD V hM₃ hδ hC₁ hLip hC₂ hSecond
          hFrame hb hbI hbL hsumF s κ t ν q qn l y p f hf Dω hLow
        refine hx.trans ?_
        rw [hall, hstep]
        change _ ≤ B * ((C_w / M) ^ (l ++ [qn]).length * Real.exp (-(r * Dω)) * n)
        simp only [List.length_append, List.length_singleton]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right hFirst₀ (pow_nonneg (div_nonneg hC_w.le hM₀.le) _))
          (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hrδ hDω)))
          (Real.exp_pos _).le (by positivity)) hn).trans_eq (by ring)
  · intro hLow
    let D := max Dω (dB S p y)
    have hLowD := WalksG.isLow_max (ptsB hM hR) (dB S) l p y hLow
      (WalksG.isLow_endpoint_distance (ptsB hM hR) (dB S) (fun p q t => S.dF_triangle p.1 q.1 t.1) l p y)
    have h := scalar_dirichlet_walk_transpose_derivatives_L2 hM hR hme heM hD V hM₃ hδ hC₁ hLip hC₂ hSecond
      hFrame hData.bond_hs hb hbI hsumS s κ t ν q l y p f hf D hLowD
    have hDle : r * Dω ≤ δ / 2 * D :=
      (mul_le_mul_of_nonneg_right hrδ hDω).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hδ.le (by norm_num)))
    refine ⟨?_, ?_⟩
    · have h₁ := h.1
      change _ ≤ scalarWalkFirstL2Coeff S N δ C₁ * (b * c) ^ l.length *
        Real.exp (-(δ / 2 * D)) * aB S y * n at h₁
      rw [hstep] at h₁
      refine h₁.trans ?_
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right hFirst₀ hPow) (Real.exp_le_exp.2 (neg_le_neg hDle))
        (Real.exp_pos _).le (by positivity)) ha) hn).trans_eq (by dsimp only [P, M, r, n]; ring)
    · have h₂ := h.2
      change _ ≤ (2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 / aB S p) *
        (b * c) ^ l.length * Real.exp (-(ρ * D)) * aB S y * n at h₂
      rw [hstep] at h₂
      have he := walk_weighted_source_spacing S hδ_sf hDω hrρ p y (hSpacing p y)
      let C₂L := 2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 / aB S p
      have hC₀ : 0 ≤ C₂L := by dsimp only [C₂L]; have := (aB_pos S p).le; positivity
      have hcomm : C₂L * (C_w / M) ^ l.length * Real.exp (-(ρ * D)) * aB S y * n =
          (C₂L * (C_w / M) ^ l.length) * (aB S y * Real.exp (-(ρ * D))) * n := by ring
      refine h₂.trans ((le_of_eq hcomm).trans ?_)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (mul_nonneg hC₀ hPow)) hn).trans ?_
      calc
        _ = (2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 * S.L) * P := by
          dsimp only [P, M, r, n]
          dsimp only [C₂L]
          field_simp [(aB_pos S p).ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hSecondB hPi

end CoreLean.WalkLocal
