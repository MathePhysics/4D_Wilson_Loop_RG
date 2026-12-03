import CoreLean.WalkClippedVectorKernel
import CoreLean.WalkVectorDirichletFirstGradientL2

/-! Second forward differences of a clipped vector Green operator in
the physical Hilbert–Schmidt block norm. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators VecUnits
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 1500000 in
-- Off the one-bond neighbourhood the first derivative has no base-site term.
/-- Compare the second difference across the boundary of a frame.
Agreement on the one-bond neighbourhood gives exact equality for the
first derivative. Outside that neighbourhood the second difference
has only a transported term, so no wider agreement is required. -/
theorem Dfw_Dfw_frame_hs_le (T : SeqDom) {D : Set (Site (SequenceAverages.N0 T))}
    {U V : Config N (SequenceAverages.N0 T)} (a : ℂ) (κ ν : Fin 4)
    (hUU : ∀ i x, x ∈ nearD T D → U i x = V i x)
    (hU : ∀ i x Z, hs (Ad (U i x) Z) ≤ 2 * hs Z)
    (hV : ∀ i x, x ∉ nearD T D → (V i x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (w : Site (SequenceAverages.N0 T) → Mat) (hw : ∀ x, x ∉ D → w x = 0)
    (x : Site (SequenceAverages.N0 T)) :
    hs (Dfw a U κ (Dfw a U ν w) x) ≤ 2 * hs (Dfw a V κ (Dfw a V ν w) x) := by
  have hi : Dfw a U ν w = Dfw a V ν w := funext (Dfw_frame_eq T hUU a ν hw)
  rw [hi]
  by_cases hx : x ∈ nearD T D
  · simp only [Dfw, hUU κ x hx]
    exact le_mul_of_one_le_left (hs_nonneg _) (by norm_num)
  · have h₀ : x ∉ D := fun h => hx (mem_nearD_of_mem h)
    have h₁ : x + unit _ ν ∉ D := fun h =>
      hx ⟨_, h, by have := SFBounds.dinf_add_unit' T x ν; rwa [Blocks.dinf_comm] at this⟩
    have hz : Dfw a V ν w x = 0 := by simp [Dfw, hw x h₀, hw _ h₁, Ad]
    let z := Dfw a V ν w (x + unit _ κ)
    change hs (a⁻¹ • (Ad (U κ x) z - Dfw a V ν w x)) ≤ 2 * hs (a⁻¹ • (Ad (V κ x) z - Dfw a V ν w x))
    rw [hz, sub_zero, sub_zero, RegularAverages.hs_smul, RegularAverages.hs_smul, hs_Ad_unitary (hV κ x hx)]
    exact (mul_le_mul_of_nonneg_left (hU κ x z) (norm_nonneg _)).trans_eq (by ring)

/-- The directional, physical second-output-difference block bound
for a local Green operator. -/
def ClippedVectorSecondL2Kernel (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (ρ B : ℝ) : Prop :=
  ∀ (y p : Bp T) (κ ν : Fin 4) (J : Form1 N (SequenceAverages.N0 T)),
    SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1) : Set (Site (SequenceAverages.N0 T))) J →
    let a := (SequenceAverages.a0 T : ℂ)
    n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1) : Set (Site (SequenceAverages.N0 T)))
      (vectorDfw a U κ (vectorDfw a U ν (P J)))) ≤
      B * Real.exp (-(ρ * T.dF y.1 p.1)) * n2 J

set_option maxHeartbeats 3300000 in
-- Use the truncated small-field frame and compare its second differences on every output site.
/-- The actual retained local inverse has the physical second forward
difference bound. At the boundary the frame comparison costs at most
a factor two in the Hilbert–Schmidt norm. -/
theorem clipped_cube_vector_second_l2_of_agree (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a KoW CW' Koₜ Cₜ : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
            (∀ μ x Z, hs (Ad (U μ x) Z) ≤ 2 * hs Z) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
              let ρ := dsf1 T N
              let Cs := CsV T N (dsf0 T) α
                (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
              let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
                (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
              ClippedVectorSecondL2Kernel T U P (7 / 8 * ρ)
                (2 * K2L T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8)) := by
  obtain ⟨m₀, hm₀, a, ha, KoW, CW', Koₜ, Cₜ, hGs⟩ :=
    Gs_l2_second_sfG G hGc hG (NeZero.pos N) hconn L hL
  refine ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV hLink α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let Uc : Config N (SequenceAverages.N0 T) := U
  obtain ⟨hW, B, u, huG, hBc, hreg, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U V hUV hα₀ hα₁ hα hsmall
  let U' := (cfgX (truncD T D B)).gauge u
  have hUU (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) : Uc μ x = U' μ x := by
    change U μ x = U' μ x
    rw [hU μ x hx]
    exact congrArg (fun X : Mat => u x * expU (Complex.I • X) *
      (u (x + unit (SequenceAverages.N0 T) μ))⁻¹) (truncD_of_mem hx : truncD T D B μ x = B μ x).symm
  have hUT (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∉ nearD T D) :
      (U' μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    have he : U' μ x = u x * (u (x + unit (SequenceAverages.N0 T) μ))⁻¹ := by
      change u x * expU (Complex.I • truncD T D B μ x) * _ = _
      have ht : truncD T D B μ x = 0 := truncD_of_not_mem hx
      rw [ht, smul_zero, expU_zero, mul_one]
    rw [he, Units.val_mul]
    exact Submonoid.mul_mem (Matrix.unitaryGroup (Fin N) ℂ) (G.unitary _ (huG x))
      (SupportCont.unitary_inv (G.unitary _ (huG _)))
  have hTl : T.L = L := hSL
  have hTr : 21 * L ≤ T.R := hRe
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h2 : 2 * T.L ≤ T.R := by omega
    exact_mod_cast h2.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  let ha₀ := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne'
  have hfr := GsD_frame hG T hRM (hn_of_mM T (hm₀.trans hm)) hW hUU 1 ha₀
  have hlocal := @hGs T hTl hm hTr B α D hW.hwide hreg (by dsimp [α]; positivity) ha' hBc u huG
  let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D ha₀
  dsimp only
  rw [hfr]
  intro y p κ ν J hJ
  classical
  let Y := Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1
  let g (x : Site (SequenceAverages.N0 T)) : ℝ := if x ∈ Y then 1 else 0
  let uInv : Site (SequenceAverages.N0 T) → Matˣ := fun x => (u x)⁻¹
  have hJ₂ : AdF1 (n := SequenceAverages.N0 T) u (AdF1 uInv J) = J := AdF1_inv_cancel u J
  have hJs (k : Fin 4) (x : Site (SequenceAverages.N0 T))
      (hx : x ∉ Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1) : AdF1 uInv J k x = 0 := by
    change Ad (uInv x) (J k x) = 0
    rw [hJ k x hx]
    simp [Ad]
  have hzero : DsUc U' 0 = 0 := by
    funext i x
    simp [DsUc, Dbw, Ad]
  have key := @hlocal y.1 p.1 y.2 p.2 (AdF1 uInv J) hJs g 1 (by norm_num)
    (fun x hx => by simp [g, Y, hx]) (fun x => by dsimp only [g]; split_ifs <;> norm_num)
  rw [hJ₂, hzero, add_zero, one_mul] at key
  have hWeight (f : Site (SequenceAverages.N0 T) → ℝ) : (∑ x, g x ^ 2 * f x) = ∑ x ∈ Y, f x := by
    have he : Finset.univ.filter (fun x => x ∈ Y) = Y := by ext x; simp
    rw [← he, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Y <;> simp [g, hx]
  rw [hWeight] at key
  let a : ℂ := SequenceAverages.a0 T
  let v := P J
  let F (κ ν : Fin 4) (i : Fin 4) (x : Site (SequenceAverages.N0 T)) :=
    Dfw a U' κ (Dfw a U' ν (v i)) x
  have hF (i : Fin 4) : vectorDfw a Uc ν v i = Dfw a Uc ν (v i) :=
    funext fun x => vectorDfw_apply a Uc ν v i x
  change n2 (restr (↑Y : Set (Site (SequenceAverages.N0 T))) (vectorDfw a Uc κ (vectorDfw a Uc ν v))) ≤ _
  rw [n2_restr_finset]
  have hbound :
      (∑ x ∈ Y, ∑ i, hs2 (vectorDfw a Uc κ (vectorDfw a Uc ν v) i x)) ≤
        (2 : ℝ) ^ 2 * ∑ x ∈ Y, ∑ k : Fin 4, ∑ j : Fin 4, nsq fun i => F k j i x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hrow : (∑ i, hs2 (vectorDfw a Uc κ (vectorDfw a Uc ν v) i x)) ≤
        (2 : ℝ) ^ 2 * nsq (fun i => F κ ν i x) := by
      unfold nsq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [vectorDfw_apply, hF, ← hs_sq, ← hs_sq, ← mul_pow]
      exact pow_le_pow_left₀ (hs_nonneg _)
        (Dfw_Dfw_frame_hs_le T a κ ν hUU hLink hUT (v i)
          (fun t ht => GsD_out hG T U' 1 D ha₀ J i ht) x) 2
    refine hrow.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact (Finset.single_le_sum (fun j _ => nsq_nonneg (fun i => F κ j i x)) (Finset.mem_univ ν)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => nsq_nonneg (fun i => F k j i x))
        (Finset.mem_univ κ))
  refine (Real.sqrt_le_sqrt hbound).trans ?_
  rw [Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left key (by norm_num)).trans_eq ?_
  have hn : √(∑ x, nsq fun i => J i x) = n2 J := by
    unfold nsq n2
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hn]
  ring

end WalkLocal
end CoreLean
