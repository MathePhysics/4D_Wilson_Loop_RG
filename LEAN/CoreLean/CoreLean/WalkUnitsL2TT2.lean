/-
`thm:walks`(iv) for the transposed terms `G'^T_ω𝒟𝒟'`, two differences of either kind on the argument, in the block
`L²` norms (BALABAN_CORE.tex), by duality from `walks_Gp_L2_DDr` (`B_walkTerm`, `P0_Dd` twice, `P0_block_le`); the
points which carry the argument are those of `ptsB2` of the first cube.
-/
module

public import CoreLean.WalkUnitsL2TT
public import CoreLean.WalkUnitsL2WDDr

@[expose] public section

open Set
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG
  CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N]

set_option maxHeartbeats 12800000 in
/-- **`thm:walks`(iv), `G'^T_ω𝒟𝒟'` in the block `L²` norms**, two differences of either kinds on the argument, by
duality from `walks_Gp_L2_DDr`. -/
theorem walks_GpT_L2_DD (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → 2 ≤ e → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          (∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁) →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {C1 C2 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) → 0 ≤ C2 →
            (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|)) →
            ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (q₀ : (WalkBridge.toScales S hM hR).Idx)
              (l : List (WalkBridge.toScales S hM hR).Idx)
              (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) (Dω : Bp S → ℝ),
              (∀ y' ∈ ptsB2 hM hR q₀, IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) l y' y (Dω y')) →
              nrm2 S (walkTermT (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l
                  (Dd b U κ (Dd b' U ν μ))) y ≤
                ∑ y' ∈ ptsB2 hM hR q₀, KDDF S S N (dsf0 S) C1 C2 *
                  (Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N *
                    (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                  (Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrm2 S μ y') := by
  obtain ⟨m1, hm1, a1, ha1, hW1⟩ := walks_Gp_L2_DDr G hGc hG hN hconn L hL
  obtain ⟨m2, hm2, a2, KoW, CW', ha2, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨max m1 m2, le_max_of_le_left hm1, min a1 a2, lt_min ha1 ha2, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2
    b κ b' ν q₀ l μ y Dω hD
  have hWb := hW1 S hM hR hme heM hSL hM3 he ((le_max_left _ _).trans hm) hRe U α α₁ hα hα₁ hsum
    (hsa.trans (min_le_left _ _)) hsmall hRM hC10 hC1 hC20 hC2
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL ((le_max_right _ _).trans hm) hRe U α α₁ hα hα₁ hsum
      (hsa.trans (min_le_right _ _)) (hsmall q hq)
  -- the symmetries
  have hBΔ : ∀ v w : Site (SequenceAverages.N0 S) → Mat, P0 (DeltaC S U v) w = P0 v (DeltaC S U w) :=
    fun v w => DeltaS_symm S.toDomSeq U (Wf S U) v w
  have hBh : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (v w : Site (SequenceAverages.N0 S) → Mat),
      P0 (hC (hW S hM hR q) v) w = P0 v (hC (hW S hM hR q) w) := fun q v w => P0_hmul S _ v w
  have hBG : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (v w : Site (SequenceAverages.N0 S) → Mat),
      P0 (GC hM hR hme heM U q v) w = P0 v (GC hM hR hme heM U q w) := fun q v w => by
    refine GC_symm hM hR hme heM U q (fun hq => ?_) v w
    obtain ⟨B, u, -, -, -, -, hGp, H, -, -, -⟩ := data q hq
    exact ⟨u, _, H.hK, hGp⟩
  -- the restriction of the conjugate to the block of `y`
  obtain ⟨Z, hZdef⟩ : ∃ Z, walkTermT (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l
      (Dd b U κ (Dd b' U ν μ)) = Z := ⟨_, rfl⟩
  rw [hZdef]
  obtain ⟨By, hBy⟩ : ∃ By, Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 = By := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Site (SequenceAverages.N0 S) → Mat, φ = fun x => if x ∈ By then (Z x)ᴴ else 0 :=
    ⟨_, rfl⟩
  have hZ2 : nrm2 S Z y ^ 2 = (P0 φ Z).re := by
    rw [nrm2, hBy, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => hs2_nonneg _), P0_apply', Complex.re_sum]
    rw [← Finset.sum_subset (Finset.subset_univ By) (fun x _ hx => by simp only [hφ, if_neg hx]; simp [ntr])]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hφ, if_pos hx, hs2]
  -- the transposition
  have hT : P0 φ Z = P0 (Dd (!b') U ν (Dd (!b) U κ (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q))
      (GC hM hR hme heM U) q₀ l φ))) μ := by
    rw [← hZdef, ← B_walkTerm P0 hBΔ hBh hBG q₀ l φ (Dd b U κ (Dd b' U ν μ)), P0_Dd S U b κ, P0_Dd S U b' ν]
  -- the norms of `φ`
  have hφy : nrm2 S φ y = nrm2 S Z y := by
    unfold nrm2
    rw [hBy]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun x hx => ?_)
    simp only [hφ, if_pos hx]
    exact hs2_conjTranspose (Z x)
  have hφz : ∀ z : Bp S, z ≠ y → nrm2 S φ z = 0 := fun z hz => nrm2_eq_zero S φ z fun x hx => by
    simp only [hφ]
    rw [if_neg]
    intro hxy
    rw [← hBy] at hxy
    exact hz (Subtype.ext ((bc_of_mem_blk S.toDomSeq z.2 hx).symm.trans (bc_of_mem_blk S.toDomSeq y.2 hxy)))
  -- the bound of `𝒟'^T G'_ωφ` at a point `y'`
  have hdz : ∀ y y' : Bp S, 0 ≤ S.dF y.1 y'.1 := fun _ _ => ENNReal.toReal_nonneg
  set K := Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N *
    (S.toContSeq).c1 (7 / 16) (dsf0 S)
  have hpt : ∀ y' : Bp S, nrm2 S (Dd (!b') U ν (Dd (!b) U κ (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q))
      (GC hM hR hme heM U) q₀ l φ))) y' ≤
      if y' ∈ ptsB2 hM hR q₀ then KDDF S S N (dsf0 S) C1 C2 * K ^ l.length *
        (Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrm2 S Z y)
      else 0 := by
    intro y'
    have hK0 : 0 ≤ KDDF S S N (dsf0 S) C1 C2 * K ^ l.length := by
      have hδ0 := dsf0_pos S
      have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
      have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
      have hK2 : 0 ≤ K2s S N (dsf0 S) := add_nonneg (K2L_nonneg S N hδ0.le) (K2Lb_nonneg S N hδ0.le)
      have hKD : 0 ≤ KDDF S S N (dsf0 S) C1 C2 := by unfold KDDF; positivity
      have hKE : 0 ≤ KE2 S C1 C2 N := by unfold KE2; positivity
      have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
      positivity
    split_ifs with hy'
    · have hb := hWb (!b') ν (!b) κ q₀ l φ y' (fun y'' => if y'' = y then Dω y' else 0) (fun y'' _ => by
        by_cases hyy : y'' = y
        · simp only [hyy, if_true]; exact hD y' hy'
        · simp only [hyy, if_false]; exact IsLow_of_nonpos hdz l y' y'' 0 le_rfl)
      refine hb.trans ?_
      by_cases hyl : y ∈ ptsB hM hR (lastCube q₀ l)
      · rw [Finset.sum_eq_single y (fun z _ hz => by rw [hφz z hz, mul_zero]) (fun h => absurd hyl h)]
        simp only [if_true, hφy]
        exact le_of_eq (by ring)
      · rw [Finset.sum_eq_zero fun z hz => by
          rw [hφz z (fun h => hyl (h ▸ hz)), mul_zero], mul_zero]
        exact mul_nonneg hK0 (mul_nonneg (Real.exp_pos _).le (nrm2_nonneg S Z y))
    · rw [walkTerm_apply]
      exact le_of_eq (nrm2_eq_zero S _ y' fun x hx => DDF_zero hM hR hme heM U q₀ _ hy' (!b') ν (!b) κ hx)
  -- the quadratic inequality
  set R := ∑ y' ∈ ptsB2 hM hR q₀, KDDF S S N (dsf0 S) C1 C2 * K ^ l.length *
      (Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrm2 S μ y')
  have hX0 := nrm2_nonneg S Z y
  have hmain : nrm2 S Z y ^ 2 ≤ nrm2 S Z y * R := by
    rw [hZ2]
    refine (Complex.re_le_norm _).trans ?_
    rw [hT]
    refine (P0_block_le S _ _).trans ?_
    calc ∑ y' : Bp S, nrm2 S (Dd (!b') U ν (Dd (!b) U κ (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q))
          (GC hM hR hme heM U) q₀ l φ))) y' * nrm2 S μ y'
        ≤ ∑ y' : Bp S, (if y' ∈ ptsB2 hM hR q₀ then KDDF S S N (dsf0 S) C1 C2 * K ^ l.length *
              (Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrm2 S Z y) else 0) * nrm2 S μ y' :=
          Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right (hpt y') (nrm2_nonneg S μ y')
      _ = ∑ y' : Bp S, (if y' ∈ ptsB2 hM hR q₀ then KDDF S S N (dsf0 S) C1 C2 * K ^ l.length *
              (Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrm2 S Z y) * nrm2 S μ y' else 0) :=
          Finset.sum_congr rfl fun y' _ => by split_ifs <;> simp
      _ = ∑ y' ∈ ptsB2 hM hR q₀, KDDF S S N (dsf0 S) C1 C2 * K ^ l.length *
              (Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrm2 S Z y) * nrm2 S μ y' := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = nrm2 S Z y * R := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y' _ => by ring
  have hR0 : 0 ≤ R := by
    have hδ0 := dsf0_pos S
    have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
    have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    have hK2 : 0 ≤ K2s S N (dsf0 S) := add_nonneg (K2L_nonneg S N hδ0.le) (K2Lb_nonneg S N hδ0.le)
    have hKD : 0 ≤ KDDF S S N (dsf0 S) C1 C2 := by unfold KDDF; positivity
    have hKE : 0 ≤ KE2 S C1 C2 N := by unfold KE2; positivity
    have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
    have hK0 : 0 ≤ K := by positivity
    exact Finset.sum_nonneg fun y' _ => mul_nonneg (by positivity)
      (mul_nonneg (Real.exp_pos _).le (nrm2_nonneg S μ y'))
  by_contra hcon
  push_neg at hcon
  nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt hR0 hcon)]

end WalkLocal
end CoreLean

end
