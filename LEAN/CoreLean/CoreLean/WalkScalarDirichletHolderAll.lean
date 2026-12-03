import CoreLean.WalkScalarDirichletHolderZero
import CoreLean.WalkScalarDirichletMixedHolderWalk
import CoreLean.WalkScalarDirichletLaplacian
import CoreLean.WalkTransposeDistance

/-! The mixed scalar Hölder estimate throughout the Dirichlet geometry. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse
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

/-- The mixed scalar coefficient including the fine-scale boundary. -/
noncomputable def scalarMixedHolderWalkCoeff (T S : SeqDom) (N : ℕ)
    (α β γ C₁ C₂ B_w B_tr Z I : ℝ) : ℝ :=
  let δ := dsf0 S
  let ρ := (7 / 8 * δ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2
  let P := scalarMixedPointwiseCoeff S N α γ C₁ C₂ B_w
  max (scalarMixedHolderCoeff T S N α β γ C₁ C₂ B_w Z I)
    (max (B_tr * I) ((1 + 12 * S.L * α) * (2 * I) * Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2))) * P)

set_option maxHeartbeats 3150000 in
-- The regularity estimate applies inside the retained set; the pointwise
-- profile supplies the fine-scale boundary and exponent-zero cases.
/-- The mixed local Hölder walk estimate for every output block, including
exponent zero and all signed differences. -/
theorem scalar_dirichlet_walk_mixed_holder_all (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B_w B_tr : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hBtr : 1 ≤ B_tr)
    (hU : ∀ (bd : Bond (SequenceAverages.N0 S)) (W : Mat), ‖Ad (U.val bd) W‖ ≤ B_tr * ‖W‖)
    (hB_w : 0 < B_w) (hcoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B_w)
    (hsum : (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q) (y : Bp S)
    (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {β γ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hγ : β ≤ γ) (hγ₀ : 0 < γ)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf z y.1 : ℝ) → ζ z = 0)
    (hζI : ∀ z, |ζ z| ≤ I)
    (hζZ : ∀ z w, (Blocks.d1 z w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 →
      |ζ z - ζ w| ≤ Z * ((Blocks.d1 z w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β) :
    ∃ C : ℝ, 0 ≤ C ∧ (C ≤ scalarMixedHolderWalkCoeff
      (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) S N α β γ C₁ C₂ B_w B_tr Z I) ∧
      ∀ (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4)
      (l : List Cube) (y' : Bp S) (f : Form) {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y'.1 ≤ (Blocks.dinf z y'.1 : ℝ) → f z = 0) →
      (∀ z, ‖f z‖ ≤ A) →
      Transports.holderNorm S.L (S.toDomSeq.sc y'.1) U γ (fun (_ : Unit) => f) ≤ B →
      ∀ Dω : ℝ, WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y y' Dω →
        let H := hCDir (N := N) S hM hR hD
        let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
          (scalarCubeOp hM hR hme heM hD U q)
        let Δ := DeltaS S.toDomSeq U (Wf S U)
        let b := B_w / (S.L : ℝ) ^ S.mM
        let c := (S.toContSeq).c1 (3 / 8) (dsf0 S)
        let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
        Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
          (fun (_ : Unit) z => (ζ z : ℂ) • Dd s U κ (WalksG.walkTerm Δ H G q l (Dd t U ν f)) z) ≤
          C * (b * c) ^ l.length * Real.exp (-((7 / 8 * dsf0 S - ε) / 2 * Dω)) * (B + 3 * A) := by
  classical
  by_cases hSpecial : β = 0 ∨ S.ef y.1 ∉ ΩD
  swap
  · have hβ : 0 < β := lt_of_le_of_ne hβ₀ (Ne.symm fun h => hSpecial (Or.inl h))
    have hyD : S.ef y.1 ∈ ΩD := not_not.mp fun h => hSpecial (Or.inr h)
    by_cases hy : y.1 ∈ ptsQt hM hR (q := q)
    · obtain ⟨hC, h⟩ := scalar_dirichlet_walk_mixed_holder hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
        hframe hW hB_w hcoef hsum hq y hy hyD hSize hβ hβ₁ hγ ζ hZ hI hζs hζI hζZ
      exact ⟨_, hC, le_max_left _ _, h⟩
    · have hC : 0 ≤ scalarMixedHolderCoeff
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) S N α β γ C₁ C₂ B_w Z I :=
        (le_max_left 0 _).trans (le_max_left _ _)
      refine ⟨0, le_rfl, hC.trans (le_max_left _ _), ?_⟩
      intro s κ t ν l y' f A B hA hB hf hfA hfB Dω hDω H G Δ b c ε
      have hzero := scalar_dirichlet_walk_holder_outside_first hM hR hme heM hD U q l y hy
        s κ (Dd t U ν f) β ζ hζs
      change Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
        (fun (_ : Unit) z => (ζ z : ℂ) • Dd s U κ (WalksG.walkTerm Δ H G q l (Dd t U ν f)) z) = 0 at hzero
      rw [hzero, zero_mul, zero_mul, zero_mul]
  obtain ⟨F, hbond⟩ := hframe q hq
  have hα := F.estimate.hα0
  obtain ⟨hCpoint, hpoint⟩ := scalar_dirichlet_walk_mixed_sup_all_lengths hM hR hme heM hD
    U hM₃ hα hC₁ hLip hC₂ hSecond hframe hW hB_w hcoef hsum hγ₀
  let δ := dsf0 S
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let ρ := (7 / 8 * δ - ε) / 2
  let M := (S.L : ℝ) ^ S.mM
  let c := (S.toContSeq).c1 (3 / 8) δ
  let p := B_w / M * c
  let C₀ := max (B_tr * I) ((1 + 12 * S.L * α) * (2 * I) * Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2)))
  let Cpoint := scalarMixedPointwiseCoeff S N α γ C₁ C₂ B_w
  have hδ : 0 < δ := dsf0_pos S
  have hε : ε ≤ δ / 8 := logL_div_le S hδ ((r1_716_le S hδ).trans hsum)
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; linarith only [hδ, hε]
  have hC₀ : 0 ≤ C₀ := (mul_nonneg (zero_le_one.trans hBtr) hI).trans (le_max_left _ _)
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hp : 0 ≤ p := by dsimp only [p, M]; positivity
  refine ⟨C₀ * Cpoint, mul_nonneg hC₀ hCpoint, le_max_right _ _, ?_⟩
  intro s κ t ν l y' f A B hA hB hf hfA hfB Dω hDω H G Δ b c' ε'
  let v := Dd s U κ (WalksG.walkTerm Δ H G q l (Dd t U ν f))
  let K := Cpoint * p ^ l.length * (B + 3 * A)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hProf (z : Bp S) (D' : ℝ)
      (hD' : WalksG.IsLow (ptsB hM hR) (fun (x w : Bp S) => S.dF x.1 w.1) l z y' D') :
      nrmB S v z ≤ K * ((S.L : ℝ) ^ S.toDomSeq.sc z.1) ^ (0 : ℕ) * Real.exp (-(ρ * D')) := by
    have h := hpoint s κ t ν q l z y' f hA hB hf hfA hfB D' hD'
    change nrmB S v z ≤ Cpoint * p ^ l.length * Real.exp (-(ρ * D')) * (B + 3 * A) at h
    exact h.trans_eq (by dsimp only [K]; simp only [pow_zero, mul_one]; ring)
  have hb := scalar_dirichlet_walk_holder_of_pointwise hM hR hme heM hD hM₃ hq U hBtr hU F (hW q hq)
    hWide hbond hRM l y y' hSize hSpecial s κ (Dd t U ν f) ζ hI hK hρ 0
    (fun x hx => hζs x (by exact_mod_cast hx)) hζI hDω hProf
  refine hb.trans_eq ?_
  change max (B_tr * I) ((1 + 12 * S.L * α) * (2 * I) * (S.L : ℝ) ^ (0 : ℕ) *
    Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2))) *
    (K * ((S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (0 : ℕ) * Real.exp (-(ρ * Dω))) =
    (C₀ * Cpoint) * p ^ l.length * Real.exp (-(ρ * Dω)) * (B + 3 * A)
  simp only [pow_zero, mul_one, ← show C₀ = _ from rfl]
  change C₀ * (K * Real.exp (-(ρ * Dω))) = _
  dsimp only [K]
  ring

omit [NeZero N] in
set_option maxHeartbeats 1500000 in
-- Restrict the source to the finitely many blocks meeting its enlarged block.
/-- Extend a single-block Hölder estimate to an enlarged source block,
with the near-block count and the corresponding distance adjustment. -/
theorem scalar_holder_of_enlarged_source (U : Config N (SequenceAverages.N0 S))
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (β : ℝ) (ζ : Fine → ℝ) (W : Module.End ℂ Form) (pts : Cube → Finset (Bp S))
    (l : List Cube) (y y' : Bp S) {ρ K Dω : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hDω : WalksG.IsLow pts (fun x z => S.dF x.1 z.1) l y y' Dω)
    (hBlock : ∀ (p : Bp S) (D' : ℝ), WalksG.IsLow pts (fun x z => S.dF x.1 z.1) l y p D' →
      ∀ (f : Form) (A : ℝ), 0 ≤ A → (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f x = 0) →
        (∀ x, ‖f x‖ ≤ A) → Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
          (fun (_ : Unit) x => (ζ x : ℂ) • W f x) ≤ K * Real.exp (-(ρ * D')) * A)
    (f : Form) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, (S.L : ℝ) ^ S.toDomSeq.sc y'.1 ≤ (Blocks.dinf x y'.1 : ℝ) → f x = 0)
    (hfA : ∀ x, ‖f x‖ ≤ A) :
    Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • W f x) ≤
      (16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ 4) *
        (K * Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2)) * Real.exp (-(ρ * Dω)) * A) := by
  classical
  let I := nearB S y'.1
  let fpart (p : Fine) (x : Fine) : Mat := if x ∈ Blk S.toDomSeq (S.toDomSeq.sc p) p then f x else 0
  have hsupp (u : Unit) (x : Fine) (hx : 2 * (S.L : ℝ) ^ S.toDomSeq.sc y'.1 < (Blocks.dinf x y'.1 : ℝ)) :
      (fun (_ : Unit) => f) u x = 0 := hf x (by
    have hpos : 0 ≤ (S.L : ℝ) ^ S.toDomSeq.sc y'.1 := by positivity
    linarith only [hx, hpos])
  have hsplit : f = ∑ p ∈ I, fpart p := by
    have h₁ := congrFun (sum_blk_restrict S y'.1 (fun (_ : Unit) => f) hsupp) ()
    funext x
    rw [Finset.sum_apply]
    exact congrFun h₁ x
  have heq : (fun (_ : Unit) x => (ζ x : ℂ) • W f x) =
      (fun (_ : Unit) x => ∑ p ∈ I, (ζ x : ℂ) • W (fpart p) x) := by
    funext i x
    rw [hsplit, map_sum, Finset.sum_apply, Finset.smul_sum]
  let E := Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2)) * Real.exp (-(ρ * Dω))
  rw [heq]
  refine (holderNorm_sum_le S I (fun p x => (ζ x : ℂ) • W (fpart p) x)).trans ?_
  calc
    _ ≤ ∑ p ∈ I, (K * E * A) := by
      refine Finset.sum_le_sum fun p hp => ?_
      let z : Bp S := ⟨p, (Finset.mem_filter.1 hp).1⟩
      let D' := Dω - S.dF p y'.1
      have hD' : WalksG.IsLow pts (fun x z => S.dF x.1 z.1) l y z D' :=
        WalksG.isLow_move_end pts (fun x z : Bp S => S.dF x.1 z.1)
          (fun x z w => S.dF_triangle x.1 z.1 w.1) l y y' z hDω
      have hn (x : Fine) : ‖fpart p x‖ ≤ A := by
        unfold fpart
        split_ifs
        · exact hfA x
        · simpa only [norm_zero] using hA
      have h := hBlock z D' hD' (fpart p) A hA (fun x hx => ite_eq_right hx) hn
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) hA)
      dsimp only [D', E]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_left (dF_nearB S hRM hp) hρ])
    _ = (I.card : ℝ) * (K * E * A) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      dsimp only [E]
      rw [← mul_assoc K]
      exact mul_le_mul_of_nonneg_right (card_blocks_near S hRM y'.1) (by positivity)

/-- The full first-output coefficient after summing over the nearby source blocks. -/
noncomputable def scalarFirstHolderWalkCoeff (T S : SeqDom) (N : ℕ)
    (α β C₁ C₂ B_tr Z I : ℝ) : ℝ :=
  let δ := dsf0 S
  let E := Real.exp (7 / 16 * δ * (8 * (S.L : ℝ) ^ 2 + 2))
  let n := 16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ 4
  let M := scalarFirstHolderCoeff T S N δ α β C₁ C₂ Z I
  let P := Real.sqrt N * Cuw1 S S N δ α C₁ 0
  let D := max (B_tr * I) ((1 + 12 * S.L * α) * (2 * I) * S.L * E)
  n * max M (D * P) * E

set_option maxHeartbeats 3500000 in
-- First use the pointwise or regularity estimate on each source block, then sum
-- the restricted sources meeting the enlarged block.
/-- The first-output Hölder estimate at every walk length and output block,
for both signed differences and an enlarged source block. -/
theorem scalar_dirichlet_walk_first_holder_all (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B_w B_tr : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hBtr : 1 ≤ B_tr)
    (hU : ∀ (bd : Bond (SequenceAverages.N0 S)) (W : Mat), ‖Ad (U.val bd) W‖ ≤ B_tr * ‖W‖)
    (hB_w : 0 ≤ B_w) (hcoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B_w)
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q) (y : Bp S)
    (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf z y.1 : ℝ) → ζ z = 0)
    (hζI : ∀ z, |ζ z| ≤ I)
    (hζZ : ∀ z w, (Blocks.d1 z w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 →
      |ζ z - ζ w| ≤ Z * ((Blocks.d1 z w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarFirstHolderWalkCoeff T S N α β C₁ C₂ B_tr Z I
    0 ≤ C ∧ ∀ (s : Bool) (κ : Fin 4) (l : List Cube) (y' : Bp S) (f : Form) {A : ℝ},
      0 ≤ A → (∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y'.1 ≤ (Blocks.dinf z y'.1 : ℝ) → f z = 0) →
      (∀ z, ‖f z‖ ≤ A) →
      ∀ Dω : ℝ, WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y y' Dω →
        let H := hCDir (N := N) S hM hR hD
        let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD U r)
        let Δ := DeltaS S.toDomSeq U (Wf S U)
        let b := B_w / (S.L : ℝ) ^ S.mM
        let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
        Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
          (fun (_ : Unit) z => (ζ z : ℂ) • Dd s U κ (WalksG.walkTerm Δ H G q l f) z) ≤
          C * (S.L : ℝ) ^ S.toDomSeq.sc y.1 * (b * c) ^ l.length * Real.exp (-(7 / 16 * dsf0 S * Dω)) * A := by
  classical
  obtain ⟨F, hbond⟩ := hframe q hq
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let δ := dsf0 S
  let ρ := 7 / 16 * δ
  let b := B_w / (S.L : ℝ) ^ S.mM
  let c := (S.toContSeq).c1 (7 / 16) δ
  let a := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let E := Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2))
  let n := 16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ 4
  let M := scalarFirstHolderCoeff T S N δ α β C₁ C₂ Z I
  let P := Real.sqrt N * Cuw1 S S N δ α C₁ 0
  let F₀ := max (B_tr * I) ((1 + 12 * S.L * α) * (2 * I) * S.L * E)
  let C := max M (F₀ * P)
  have hδ : 0 < δ := dsf0_pos S
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hα := F.estimate.hα0
  have hM₀ : 0 ≤ M := le_max_left _ _
  have hC : 0 ≤ C := hM₀.trans (le_max_left _ _)
  have hP : 0 ≤ P := mul_nonneg (Real.sqrt_nonneg _) (scalar_walk_first_sup_coeff_nonneg S N 0 hδ.le hα hC₁)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  change 0 ≤ n * C * E ∧ _
  refine ⟨by positivity, ?_⟩
  intro s κ l y' f A hA hf hfA Dω hDω H G Δ b' c'
  let W := DdL s U κ * WalksG.walkTerm Δ H G q l
  let K := C * a * (b * c) ^ l.length
  have hK : 0 ≤ K := by dsimp only [K, a]; positivity
  have hBlock (z : Bp S) (D' : ℝ)
      (hD' : WalksG.IsLow (ptsB hM hR) (fun (x w : Bp S) => S.dF x.1 w.1) l y z D')
      (f₀ : Form) (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
      (hf₀ : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f₀ x = 0)
      (hAf₀ : ∀ x, ‖f₀ x‖ ≤ A₀) :
      Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • W f₀ x) ≤
        K * Real.exp (-(ρ * D')) * A₀ := by
    let v := Dd s U κ (WalksG.walkTerm Δ H G q l f₀)
    let K₀ := P * (b * c) ^ l.length * A₀
    have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
    by_cases hSpecial : β = 0 ∨ S.ef y.1 ∉ ΩD
    · have hProf (w : Bp S) (Dw : ℝ)
          (hDw : WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) l w z Dw) :
          nrmB S v w ≤ K₀ * ((S.L : ℝ) ^ S.toDomSeq.sc w.1) ^ (1 : ℕ) * Real.exp (-(ρ * Dw)) := by
        have hh := (scalar_dirichlet_walk_first_and_lap_pointwise hM hR hme heM hD U hM₃
          hα hC₁ hLip hC₂ hSecond hframe hW hB_w hcoef hsum s κ q l w z f₀ hf₀ hA₀ hAf₀ Dw hDw).1
        have hScale : Cuw1 S S N δ α C₁ (S.toDomSeq.sc w.1) = Cuw1 S S N δ α C₁ 0 *
            (S.L : ℝ) ^ S.toDomSeq.sc w.1 := by simp [Cuw1]
        refine hh.trans_eq ?_
        change (Real.sqrt N * Cuw1 S S N δ α C₁ (S.toDomSeq.sc w.1)) *
          ((b * c) ^ l.length * Real.exp (-(7 / 8 * δ / 2 * Dw)) * A₀) =
          K₀ * ((S.L : ℝ) ^ S.toDomSeq.sc w.1) ^ (1 : ℕ) * Real.exp (-(ρ * Dw))
        rw [hScale, show 7 / 8 * δ / 2 = ρ by dsimp only [ρ]; ring, pow_one]
        dsimp only [K₀, P]
        ring
      have hh := scalar_dirichlet_walk_holder_of_pointwise hM hR hme heM hD hM₃ hq U hBtr hU F (hW q hq)
        hWide hbond hRM l y z hSize hSpecial s κ f₀ ζ hI hK₀ hρ 1
        (fun x hx => hζs x (by exact_mod_cast hx)) hζI hD' hProf
      refine hh.trans ?_
      simp only [pow_one]
      change F₀ * (K₀ * a * Real.exp (-(ρ * D'))) ≤ _
      dsimp only [K, K₀]
      have hdom : F₀ * P ≤ C := le_max_right _ _
      have hmul : 0 ≤ a * (b * c) ^ l.length * Real.exp (-(ρ * D')) * A₀ := by dsimp only [a]; positivity
      exact (le_of_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right hdom hmul).trans_eq (by ring))
    · have hβ : 0 < β := lt_of_le_of_ne hβ₀ (Ne.symm fun h => hSpecial (Or.inl h))
      have hyD : S.ef y.1 ∈ ΩD := not_not.mp fun h => hSpecial (Or.inr h)
      by_cases hy : y.1 ∈ ptsQt hM hR (q := q)
      swap
      · exact (scalar_dirichlet_walk_holder_outside_first hM hR hme heM hD U q l y hy s κ f₀ β ζ hζs).trans_le
          (by positivity)
      let Ds (p : Bp S) := if p = z then D' else 0
      have hDs (p : Bp S) (_ : p ∈ ptsB hM hR (WalksG.lastCube q l)) :
          WalksG.IsLow (ptsB hM hR) (fun (x w : Bp S) => S.dF x.1 w.1) l y p (Ds p) := by
        by_cases hp : p = z
        · subst p; simpa only [Ds, if_true] using hD'
        · simp only [Ds, if_neg hp]
          exact WalksG.IsLow_nonpos _ _ (fun _ _ => S.dF_nonneg _ _) l y p le_rfl
      have hSum : (∑ w ∈ ptsB hM hR (WalksG.lastCube q l), Real.exp (-(ρ * Ds w)) * nrmB S f₀ w) ≤
          Real.exp (-(ρ * D')) * A₀ := by
        have hzero (w : Bp S) (hw : w ≠ z) : nrmB S f₀ w = 0 := by
          refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
          rw [hf₀ x (fun he => hw (Subtype.ext ((bc_of_mem_blk S.toDomSeq w.2 hx).symm.trans
            (bc_of_mem_blk S.toDomSeq z.2 he)))), norm_zero]
        by_cases hz : z ∈ ptsB hM hR (WalksG.lastCube q l)
        · rw [Finset.sum_eq_single_of_mem z hz (fun w _ hw => by rw [hzero w hw, mul_zero])]
          simp only [Ds, if_true]
          exact mul_le_mul_of_nonneg_left (nrmB_le_of hA₀ fun x _ => hAf₀ x) (Real.exp_pos _).le
        · rw [Finset.sum_eq_zero fun w hw => by rw [hzero w (fun he => hz (he ▸ hw)), mul_zero]]
          positivity
      have hh := scalar_dirichlet_walk_first_holder hM hR hme heM hD U hM₃ hq hC₁ hLip hC₂ hSecond
        F (hW q hq) hbond (fun r hr => ⟨(hframe r hr).choose⟩) hB_w hcoef hsum
        s κ y hy hyD hSize hβ hβ₁ l f₀ ζ hZ hI hζs hζI hζZ Ds hDs
      change _ ≤ (M * a) * (b * c) ^ l.length * _ at hh
      refine (hh.trans (mul_le_mul_of_nonneg_left hSum (by dsimp only [a]; positivity))).trans ?_
      have hMC : M ≤ C := le_max_left _ _
      dsimp only [K]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC (by dsimp only [a]; positivity))
          (pow_nonneg (mul_nonneg hb hc) _)) (by positivity)).trans_eq (by ring)
  have hh := scalar_holder_of_enlarged_source hM hR U hRM β ζ W (ptsB hM hR) l y y' hρ hK hDω hBlock f hA hf hfA
  refine hh.trans_eq ?_
  change n * (K * E * Real.exp (-(ρ * Dω)) * A) = n * C * E * a * (b * c) ^ l.length * Real.exp (-(ρ * Dω)) * A
  dsimp only [K]
  ring

end CoreLean.WalkLocal
