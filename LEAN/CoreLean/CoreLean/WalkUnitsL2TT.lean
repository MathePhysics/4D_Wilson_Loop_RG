/-
`thm:walks`(iv) for the transposed terms `G'^T_ω𝒟'`, a difference of either kind on the argument only, in the block `L²`
norms (BALABAN_CORE.tex): `G'^T_ω` is the transpose of `G'_ω` for `P₀` (`B_walkTerm`: `Δ'_𝖺` and `h_□` are symmetric,
`G'_□` at `𝐔 = V^u` is `Ad_uG'_□(V)Ad_u⁻¹` with `G'_□(V)` symmetric and `P₀` invariant under `Ad_u`), so that
`‖G'^T_ω𝒟'μ‖²_{2,Δ(y)} = Re P₀(φ, G'^T_ω𝒟'μ) = Re P₀(𝒟'^T G'_ωφ, μ)` with `φ` the conjugate of the restriction to `Δ(y)`,
and the block Cauchy–Schwarz inequality with `walks_Gp_L2_Db` gives the bound.

* `P0_AdL0`, `GC_symm`: the symmetry of the local operators at `𝐔`;
* `P0_block_le`: `|P₀(A, B)| ≤ Σ_y ‖A‖_{2,Δ(y)}‖B‖_{2,Δ(y)}`;
* `IsLow_of_nonpos`;
* `walks_GpT_L2_D`: `[G'^T_ω𝒟'μ]_y ≤ Σ_{y' ∈ □₀} C_*e^{4δ}K_{DF}a_{j(y')}(C_*e^{4δ}K_Ec₁)^{|ω|}e^{-(δ/2)D(y')}[μ]_{y'}`
  for every lower bound `D(y')` of the lengths of the chains from `y'` through `ω` to `y`.
-/
module

public import CoreLean.WalkUnitsL2WD
public import CoreLean.WalksGT

@[expose] public section

open Set
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalksG

/-- Every nonpositive number is a lower bound of the lengths of the chains. -/
lemma IsLow_of_nonpos {β D : Type*} {pts : D → Finset β} {d : β → β → ℝ} (hd : ∀ y y', 0 ≤ d y y') :
    ∀ (l : List D) (x y' : β) (D₀ : ℝ), D₀ ≤ 0 → IsLow pts d l x y' D₀
  | [], x, y', D₀, h => by simp only [IsLow]; linarith [hd x y']
  | _ :: l, x, y', D₀, h => fun z _ => IsLow_of_nonpos hd l z y' _ (by linarith [hd x z])

end WalksG

namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG
  CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N]

/-- `P₀` is invariant under `Ad_u`. -/
lemma P0_AdL0 (T : SeqDom) (u : Site (SequenceAverages.N0 T) → GLN) (f g : Site (SequenceAverages.N0 T) → Mat) :
    P0 (SFCov.AdL0 T u f) (SFCov.AdL0 T u g) = P0 f g := by
  rw [P0_apply', P0_apply']
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [SFCov.AdL0_apply]
  rw [ntr_Ad_mul, Ad_inv_Ad]

/-- **The block Cauchy–Schwarz inequality** `|P₀(A, B)| ≤ Σ_y ‖A‖_{2,Δ(y)}‖B‖_{2,Δ(y)}`. -/
lemma P0_block_le (S : SeqDom) (A B : Site (SequenceAverages.N0 S) → Mat) :
    ‖P0 A B‖ ≤ ∑ y : Bp S, nrm2 S A y * nrm2 S B y := by
  have h1 : ‖P0 A B‖ ≤ ∑ x, hs (A x) * hs (B x) := by
    rw [P0_apply']
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_ntr_mul_le _ _)
  refine h1.trans ?_
  rw [sum_blocks S.toDomSeq (fun x => hs (A x) * hs (B x))]
  rw [← Finset.sum_coe_sort (detB S.toDomSeq)]
  refine Finset.sum_le_sum fun y _ => ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1) (fun x => hs (A x))
    (fun x => hs (B x))
  simp only [hs_sq] at hcs
  exact hcs

section Walks

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)

/-- **The local operators at `𝐔` are symmetric**, given `G'_□(𝐔) = Ad_uG'_□(V)Ad_u⁻¹` with `G'_□(V)` invertible. -/
lemma GC_symm (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (hdata : ∀ hq : (WalkBridge.toDomains S hM hR).InD q, ∃ (u : Site (SequenceAverages.N0 S) → GLN)
      (V : Config N (SequenceAverages.N0 S)),
      IsUnit (ckern (piD (cubeD (S := S) hM hR hq hme heM)) (DeltaS (cubeT hM hR hq hme heM).toDomSeq V
        (Wf (cubeT hM hR hq hme heM) V))) ∧
      Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
        SFCov.AdL0 (cubeT hM hR hq hme heM) u *
          Gp' (cubeT hM hR hq hme heM).toDomSeq V (Wf (cubeT hM hR hq hme heM) V) (cubeD (S := S) hM hR hq hme heM) *
          SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (v w : Site (SequenceAverages.N0 S) → Mat) :
    P0 (GC hM hR hme heM U q v) w = P0 v (GC hM hR hme heM U q w) := by
  classical
  by_cases hq : (WalkBridge.toDomains S hM hR).InD q
  · obtain ⟨u, V, hK, hGp⟩ := hdata hq
    set T := cubeT hM hR hq hme heM
    have hGa : ∀ f : Site (SequenceAverages.N0 S) → Mat,
        Gp' T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) f =
          SFCov.AdL0 T u (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM)
            (SFCov.AdL0 T (fun x => (u x)⁻¹) f)) := fun f => by rw [hGp]; rfl
    rw [GC_apply hM hR hme heM U hq, GC_apply hM hR hme heM U hq, hGa, hGa]
    have hid : ∀ f : Site (SequenceAverages.N0 S) → Mat,
        SFCov.AdL0 T u (SFCov.AdL0 T (fun x => (u x)⁻¹) f) = f := fun f => by
      have := congrArg (fun M => M f) (SFCov.AdL0_mul_inv T u)
      exact this
    calc P0 (SFCov.AdL0 T u (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM)
          (SFCov.AdL0 T (fun x => (u x)⁻¹) v))) w
        = P0 (SFCov.AdL0 T u (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM)
          (SFCov.AdL0 T (fun x => (u x)⁻¹) v))) (SFCov.AdL0 T u (SFCov.AdL0 T (fun x => (u x)⁻¹) w)) := by
          rw [hid]
      _ = P0 (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM)
          (SFCov.AdL0 T (fun x => (u x)⁻¹) v)) (SFCov.AdL0 T (fun x => (u x)⁻¹) w) := P0_AdL0 T u _ _
      _ = P0 (SFCov.AdL0 T (fun x => (u x)⁻¹) v) (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM)
          (SFCov.AdL0 T (fun x => (u x)⁻¹) w)) := Gp'_symm T.toDomSeq V (Wf T V) _ hK _ _
      _ = P0 (SFCov.AdL0 T u (SFCov.AdL0 T (fun x => (u x)⁻¹) v)) (SFCov.AdL0 T u
          (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM) (SFCov.AdL0 T (fun x => (u x)⁻¹) w))) :=
          (P0_AdL0 T u _ _).symm
      _ = _ := by rw [hid]; rfl
  · simp only [GC, dif_neg hq, ContinuousLinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end Walks
/-- **`thm:walks`(iv), `G'^T_ω𝒟'` in the block `L²` norms**, a difference of either kind on the argument, by duality from
`walks_Gp_L2_Db`. -/
theorem walks_GpT_L2_D (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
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
            ∀ (b' : Bool) (ν : Fin 4) (q₀ : (WalkBridge.toScales S hM hR).Idx)
              (l : List (WalkBridge.toScales S hM hR).Idx)
              (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) (Dω : Bp S → ℝ),
              (∀ y' ∈ ptsB hM hR q₀, IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) l y' y (Dω y')) →
              nrm2 S (walkTermT (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l
                  (Dd b' U ν μ)) y ≤
                ∑ y' ∈ ptsB hM hR q₀, Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KDF2b S C1 *
                    (S.L : ℝ) ^ (S.toDomSeq).sc y'.1 *
                  (Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N *
                    (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                  (Real.exp (-(dsf0 S / 2 * Dω y')) * nrm2 S μ y') := by
  obtain ⟨m1, hm1, a1, ha1, hW1⟩ := walks_Gp_L2_Db G hGc hG hN hconn L hL
  obtain ⟨m2, hm2, a2, KoW, CW', ha2, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨max m1 m2, le_max_of_le_left hm1, min a1 a2, lt_min ha1 ha2, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2
    b' ν q₀ l μ y Dω hD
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
      (Dd b' U ν μ) = Z := ⟨_, rfl⟩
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
  have hT : P0 φ Z = P0 (Dd (!b') U ν (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q))
      (GC hM hR hme heM U) q₀ l φ)) μ := by
    rw [← hZdef, ← B_walkTerm P0 hBΔ hBh hBG q₀ l φ (Dd b' U ν μ), P0_Dd S U b' ν]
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
  have hpt : ∀ y' : Bp S, nrm2 S (Dd (!b') U ν (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q))
      (GC hM hR hme heM U) q₀ l φ)) y' ≤
      if y' ∈ ptsB hM hR q₀ then Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KDF2b S C1 *
        (S.L : ℝ) ^ (S.toDomSeq).sc y'.1 * K ^ l.length * (Real.exp (-(dsf0 S / 2 * Dω y')) * nrm2 S Z y)
      else 0 := by
    intro y'
    split_ifs with hy'
    · have hb := hWb (!b') ν q₀ l φ y' (fun y'' => if y'' = y then Dω y' else 0) (fun y'' _ => by
        by_cases hyy : y'' = y
        · simp only [hyy, if_true]; exact hD y' hy'
        · simp only [hyy, if_false]; exact IsLow_of_nonpos hdz l y' y'' 0 le_rfl)
      refine hb.trans ?_
      have hbF0 : 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KDF2b S C1 *
          (S.L : ℝ) ^ (S.toDomSeq).sc y'.1 * K ^ l.length := by
        have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
        have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
        have hKD : 0 ≤ KDF2b S C1 := by unfold KDF2b; positivity
        have hKE : 0 ≤ KE2 S C1 C2 N := by unfold KE2; positivity
        have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
        positivity
      by_cases hyl : y ∈ ptsB hM hR (lastCube q₀ l)
      · rw [Finset.sum_eq_single y (fun z _ hz => by rw [hφz z hz, mul_zero]) (fun h => absurd hyl h)]
        simp only [if_true, hφy]
        exact le_of_eq (by ring)
      · rw [Finset.sum_eq_zero fun z hz => by
          rw [hφz z (fun h => hyl (h ▸ hz)), mul_zero], mul_zero]
        exact mul_nonneg hbF0 (mul_nonneg (Real.exp_pos _).le (nrm2_nonneg S Z y))
    · rw [walkTerm_apply]
      refine le_of_eq (nrm2_eq_zero S _ y' fun x hx => ?_)
      have h0 : nrmB S (Dd (!b') U ν (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀
          (applyE (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) l φ))) y' = 0 := by
        cases b'
        · exact (DF_vanish hM hR hme heM U q₀ _ hy' ν).1
        · exact (DF_vanish hM hR hme heM U q₀ _ hy' ν).2.1
      have := norm_le_nrmB (Dd (!b') U ν (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀
        (applyE (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) l φ))) y' hx
      rw [h0] at this
      exact norm_le_zero_iff.1 this
  -- the quadratic inequality
  set R := ∑ y' ∈ ptsB hM hR q₀, Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KDF2b S C1 *
      (S.L : ℝ) ^ (S.toDomSeq).sc y'.1 * K ^ l.length * (Real.exp (-(dsf0 S / 2 * Dω y')) * nrm2 S μ y')
  have hX0 := nrm2_nonneg S Z y
  have hmain : nrm2 S Z y ^ 2 ≤ nrm2 S Z y * R := by
    rw [hZ2]
    refine (Complex.re_le_norm _).trans ?_
    rw [hT]
    refine (P0_block_le S _ _).trans ?_
    calc ∑ y' : Bp S, nrm2 S (Dd (!b') U ν (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q))
          (GC hM hR hme heM U) q₀ l φ)) y' * nrm2 S μ y'
        ≤ ∑ y' : Bp S, (if y' ∈ ptsB hM hR q₀ then Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) *
            KDF2b S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y'.1 * K ^ l.length *
              (Real.exp (-(dsf0 S / 2 * Dω y')) * nrm2 S Z y) else 0) * nrm2 S μ y' :=
          Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right (hpt y') (nrm2_nonneg S μ y')
      _ = ∑ y' : Bp S, (if y' ∈ ptsB hM hR q₀ then Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) *
            KDF2b S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y'.1 * K ^ l.length *
              (Real.exp (-(dsf0 S / 2 * Dω y')) * nrm2 S Z y) * nrm2 S μ y' else 0) :=
          Finset.sum_congr rfl fun y' _ => by split_ifs <;> simp
      _ = ∑ y' ∈ ptsB hM hR q₀, Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) *
            KDF2b S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y'.1 * K ^ l.length *
              (Real.exp (-(dsf0 S / 2 * Dω y')) * nrm2 S Z y) * nrm2 S μ y' := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = nrm2 S Z y * R := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y' _ => by ring
  have hR0 : 0 ≤ R := by
    have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
    have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    have hKD : 0 ≤ KDF2b S C1 := by unfold KDF2b; positivity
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
