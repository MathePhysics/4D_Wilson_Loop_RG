import CoreLean.WalkVectorDirichletProjectionComm
import CoreLean.WalkVectorDirichletEllipticRemainder

/-! The local projection commutator applied before the clipped Green operator. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 3900000 in
-- Apply the order-minus-two projection estimate before the Green operator.
/-- The transposed local projection commutator, for one local source
block. The bound is linear in the constant controlling cutoff variation. -/
theorem clipped_vector_transposed_projection_commutator (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (D : Set (Site (SequenceAverages.N0 T)))
    (F Q : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    (h : Site (SequenceAverages.N0 T) → ℝ) (J : Form1 N (SequenceAverages.N0 T)) (p : Bp T)
    {Bv Bg b H K ρ γ c : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hb : 0 ≤ b) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγρ : γ ≤ ρ / 2) (hc : 0 ≤ c)
    (hρ' : ρ ≤ 7 / 8 * dsf1 T N) (hF : ClippedVectorKernel T U F Bv Bg)
    (hε : 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 16 * dB T y z)) ≤ c)
    (hQ : BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ b (-2) ρ)
    (hJ : nrmB1 T J p ≤ H) (hJ₀ : ∀ y : Bp T, y ≠ p → nrmB1 T J y = 0)
    (hvar : ∀ x ∈ D, ∀ z, |h z - h x| ≤ K * Real.exp (γ * T.dF x z))
    (hRead : ∀ f : Form1 N (SequenceAverages.N0 T),
      F (fun i => (bondsOf D i).indicator (f i)) = F f) :
    ∀ k z, ‖F (HL h (Q J) - Q (HL h J)) k z‖ ≤
      (2 * Real.sqrt N * Bv * Real.exp (2 * ρ) * (T.L : ℝ) ^ 2) *
      (SequenceAverages.a0 T ^ 2 * c * (T.L : ℝ) ^ 4 * (b * K * Real.exp (4 * γ) * H)) *
      c * Real.exp (-(ρ / 16 * T.dF z p.1)) := by
  classical
  let a := SequenceAverages.a0 T
  let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let L := (T.L : ℝ)
  let B := H * aB T p ^ (-2 : ℤ)
  let C := a ^ 2 * c * L ^ 4 * (b * K * Real.exp (4 * γ) * H)
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ) * L ^ 2
  let W := HL h (Q J) - Q (HL h J)
  let W' : Form1 N (SequenceAverages.N0 T) := fun i => (bondsOf D i).indicator (W i)
  have hB : 0 ≤ B := mul_nonneg hH (zpow_pos (aB_pos T p) _).le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hsum₈ (y : Bp T) : ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_).trans (hsum y)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg T y z))
  have hbJ (y : Bp T) :
      nrmB1 T J y ≤ B * aB T y ^ (2 : ℤ) * Real.exp (-(ρ * dB T y p)) := by
    by_cases hy : y = p
    · subst y
      have he : dB T p p = 0 := dF_self T p.1
      have hcanc : aB T p ^ (-2 : ℤ) * aB T p ^ (2 : ℤ) = 1 := by
        rw [← zpow_add₀ (aB_pos T p).ne', show (-2 + 2 : ℤ) = 0 by norm_num, zpow_zero]
      simpa only [B, he, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_assoc H, hcanc] using hJ
    · rw [hJ₀ y hy]
      exact mul_nonneg (mul_nonneg hB (zpow_pos (aB_pos T y) _).le) (Real.exp_pos _).le
  have hW (i : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      (a * L ^ T.toDomSeq.sc x) ^ 2 * ‖W' i x‖ ≤
        C * Real.exp (-(ρ / 8 * dB T ⟨bc T.toDomSeq x, bc_mem_detB T x⟩ p)) := by
    let y : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
    by_cases hx : x ∈ bondsOf D i
    · have hv := vector_projection_cutoff_commutator_site T Q h J y p x (mem_blk_bc T x) i
        hb hB hK hρ hγ hγρ hε hsum₈ hQ hbJ (hvar x hx.1)
      have hn : ‖W i x‖ = ‖(Q (HL h J) - HL h (Q J)) i x‖ := by
        change ‖HL h (Q J) i x - Q (HL h J) i x‖ = ‖Q (HL h J) i x - HL h (Q J) i x‖
        exact norm_sub_rev _ _
      have hscale : L ^ T.toDomSeq.sc x = aB T y := by
        change _ = L ^ T.toDomSeq.sc (bc T.toDomSeq x)
        rw [sc_bc]
      have hrat : aB T y ^ 2 * aB T p ^ (-2 : ℤ) ≤ L ^ 2 * Real.exp (2 * ε * dB T y p) := by
        have hd : dB T p y = dB T y p := T.dF_comm _ _
        have hup := aB_up T p y
        rw [hd] at hup
        change aB T y ≤ L * aB T p * Real.exp (ε * dB T y p) at hup
        have hpow := pow_le_pow_left₀ (aB_pos T y).le hup 2
        have hh := mul_le_mul_of_nonneg_right hpow (zpow_pos (aB_pos T p) (-2 : ℤ)).le
        refine hh.trans_eq ?_
        rw [zpow_neg, zpow_ofNat, mul_pow, mul_pow, ← Real.exp_nat_mul]
        simp only [Nat.cast_ofNat]
        field_simp [(aB_pos T p).ne'] <;> ring
      have he : L ^ 2 * Real.exp (2 * ε * dB T y p) * Real.exp (-(ρ / 4 * dB T y p)) ≤
          L ^ 2 * Real.exp (-(ρ / 8 * dB T y p)) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_right hε (dB_nonneg T y p)
        linarith only [hm]
      change _ * ‖(bondsOf D i).indicator (W i) x‖ ≤ _
      rw [Set.indicator_of_mem hx, hn, hscale]
      refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
      let C' := a ^ 2 * c * L ^ 2 * (b * K * Real.exp (4 * γ) * H)
      have hC' : 0 ≤ C' := by dsimp only [C']; positivity
      calc
        _ = C' * ((aB T y ^ 2 * aB T p ^ (-2 : ℤ)) * Real.exp (-(ρ / 4 * dB T y p))) := by
          dsimp only [B, C', L]; ring
        _ ≤ C' * (L ^ 2 * Real.exp (-(ρ / 8 * dB T y p))) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hrat (Real.exp_pos _).le).trans he) hC'
        _ = _ := by dsimp only [C', C]; ring
    · change _ * ‖(bondsOf D i).indicator (W i) x‖ ≤ _
      rw [Set.indicator_of_notMem hx, norm_zero, mul_zero]
      positivity
  intro k z
  have happly := clipped_vector_scaled_source_blocks T U F hBv hBg hρ hρ' hF Finset.univ W'
    (fun y => C * Real.exp (-(ρ / 8 * dB T y p))) (fun _ _ => by positivity) hW
    (fun _ _ hx => (hx (Finset.mem_univ _)).elim) k z
  change ‖F W k z‖ ≤ _
  rw [← hRead W]
  refine happly.trans ?_
  have hsum' : ∑ y : Bp T, Real.exp (-((ρ - 2 * ε) * T.dF z y.1)) *
      (C * Real.exp (-(ρ / 8 * dB T y p))) ≤ C * c * Real.exp (-(ρ / 16 * T.dF z p.1)) := by
    calc
      _ ≤ ∑ y : Bp T, (C * Real.exp (-(ρ / 16 * T.dF z p.1))) *
          Real.exp (-(ρ / 16 * dB T p y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hd : dB T p y = dB T y p := T.dF_comm _ _
        rw [hd]
        change Real.exp (-((ρ - 2 * ε) * T.dF z y.1)) *
          (C * Real.exp (-(ρ / 8 * dB T y p))) ≤ _
        calc
          _ = C * (Real.exp (-((ρ - 2 * ε) * T.dF z y.1)) *
              Real.exp (-(ρ / 8 * dB T y p))) := by ring
          _ ≤ C * (Real.exp (-(ρ / 16 * T.dF z p.1)) * Real.exp (-(ρ / 16 * dB T y p))) := by
            rw [← Real.exp_add, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
            have htri := mul_le_mul_of_nonneg_left (T.dF_triangle z y.1 p.1)
              (by positivity : 0 ≤ ρ / 16)
            have hx := mul_le_mul_of_nonneg_right (show ρ / 16 ≤ ρ - 2 * ε by linarith [hε])
              (T.dF_nonneg z y.1)
            have hy := mul_le_mul_of_nonneg_right (show ρ / 16 ≤ ρ / 8 by linarith)
              (T.dF_nonneg y.1 p.1)
            change -((ρ - 2 * ε) * T.dF z y.1) + -(ρ / 8 * T.dF y.1 p.1) ≤
              -(ρ / 16 * T.dF z p.1) + -(ρ / 16 * T.dF y.1 p.1)
            linarith only [htri, hx, hy]
          _ = _ := (mul_assoc _ _ _).symm
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hsum p) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum' hV).trans_eq (by dsimp only [a, C, V, L]; ring)

set_option maxHeartbeats 3500000 in
-- The clipped domain stays within the region where the cutoff variation is controlled.
open WalkBridge PartitionUnity CompressedInverse in
/-- The retained transposed local projection commutator gains an
inverse large-block factor for each single local source block. -/
theorem vector_dirichlet_transposed_projection_commutator_bound
    {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))
    {Bv Bg b H ρ γ c C₁ : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγρ : γ ≤ ρ / 2) (hc : 0 ≤ c)
    (hC₁ : 0 ≤ C₁) (hprof : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir hM hR hme heM hD q
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let Q : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := vectorDirichletDP hG T U D
    let h := hWDir S hM hR hD q
    let K := (776 * max C₁ 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
      (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    (ρ ≤ 7 / 8 * dsf1 T N) → ClippedVectorKernel T U F Bv Bg →
    (2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8) →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 16 * dB T y z)) ≤ c) →
    BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ b (-2) ρ →
    ∀ p : Bp T, nrmB1 T J p ≤ H → (∀ y : Bp T, y ≠ p → nrmB1 T J y = 0) →
      ∀ k z, ‖HL h (F (HL h (Q J) - Q (HL h J))) k z‖ ≤
        (2 * Real.sqrt N * Bv * Real.exp (2 * ρ) * (T.L : ℝ) ^ 2) *
        (SequenceAverages.a0 T ^ 2 * c * (T.L : ℝ) ^ 4 * (b * K * Real.exp (4 * γ) * H)) *
        c * Real.exp (-(ρ / 16 * T.dF z p.1)) := by
  classical
  dsimp only
  intro hρ' hF hε hsum hQ p hJ hJ₀ k z
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := scalarCubeDir hM hR hme heM hD q
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let Q : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := vectorDirichletDP hG T U D
  let h := hWDir S hM hR hD q
  let K := (776 * max C₁ 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
    (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
  have hK : 0 ≤ K := by
    have h := sub_pos.mpr hγS
    have hmax : (0 : ℝ) ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
    dsimp only [K]
    positivity
  have hvar (x : Site (SequenceAverages.N0 S)) (hx : x ∈ D)
      (z : Site (SequenceAverages.N0 S)) : |h z - h x| ≤ K * Real.exp (γ * T.dF x z) := by
    dsimp only [D, scalarCubeDir] at hx
    rw [dite_eq_left hq] at hx
    have hdist : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hqt).ρ 0 :=
      hx.2
    have hr := rho_zero_add_le hM hR hme heM (r := 0) hqt
    have hη := eta_pos (k := S.k) S.Lpos
    have hs := sM_pos (S := S) q.1
    have hn : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1 := by
      push_cast at hr
      linarith
    exact dir_cutoff_weighted_variation hM hR hD hme heM hq S.one_le_R hC₁ hprof hn hγS z
  have hRead (f : Form1 N (SequenceAverages.N0 S)) :
      F (fun i => (bondsOf D i).indicator (f i)) = F f := by
    have he : piF1 hG D (fun i => (bondsOf D i).indicator (f i)) = piF1 hG D f := by
      funext i x
      change (bondsOf D i).indicator (fun z => piProj hG ((bondsOf D i).indicator (f i) z)) x =
        (bondsOf D i).indicator (fun z => piProj hG (f i z)) x
      by_cases hx : x ∈ bondsOf D i
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx]
    have hp (v : Form1 N (SequenceAverages.N0 S)) : F (piF1 hG D v) = F v :=
      cinv_P (piF1_idem hG D) v
    rw [← hp (fun i => (bondsOf D i).indicator (f i)), he, hp]
  have hbound := clipped_vector_transposed_projection_commutator T U D F Q h J p
    hBv hBg hb hH hK hρ hγ hγρ hc hρ' hF hε hsum hQ hJ hJ₀ hvar hRead k z
  have hmem : h z ∈ Set.Icc (0 : ℝ) 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
  change ‖(h z : ℂ) • F (HL h (Q J) - Q (HL h J)) k z‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hmem.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hmem.2).trans hbound

set_option maxHeartbeats 2200000 in
-- The original inner source block is also a block of the local sequence.
open WalkBridge PartitionUnity in
/-- The transposed local projection commutator on an inner source
block of the original sequence. -/
theorem vector_dirichlet_transposed_projection_commutator_inner
    {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))
    {Bv Bg b H ρ γ c C₁ : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hJ : ∀ i x, ‖J i x‖ ≤ H) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγρ : γ ≤ ρ / 2) (hc : 0 ≤ c)
    (hC₁ : 0 ≤ C₁) (hprof : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir hM hR hme heM hD q
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let Q : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) := vectorDirichletDP hG T U D
    let h := hWDir S hM hR hD q
    let K := (776 * max C₁ 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
      (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    (ρ ≤ 7 / 8 * dsf1 T N) → ClippedVectorKernel T U F Bv Bg →
    (2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8) →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 16 * dB T y z)) ≤ c) →
    BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ b (-2) ρ →
    ∀ p : Bp S, p ∈ inF hM hR (q := q) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ k z, ‖HL h (F (HL h (Q J) - Q (HL h J))) k z‖ ≤
        (2 * Real.sqrt N * Bv * Real.exp (2 * ρ) * (T.L : ℝ) ^ 2) *
        (SequenceAverages.a0 T ^ 2 * c * (T.L : ℝ) ^ 4 * (b * K * Real.exp (4 * γ) * (4 * H))) *
        c * (Real.exp (2 * (ρ / 16)) * Real.exp (-(ρ / 16 * S.dF (bc S.toDomSeq z) p.1))) := by
  classical
  dsimp only
  intro hρ' hF hε hsum hQ p hp hsrc k z
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  have hpnear := inF_near hM hR hqt p hp
  have hdet : p.1 ∈ detB T.toDomSeq := (detB_near_iff hM hR hqt hme heM
    (hpnear.trans (by linarith [sM_pos (S := S) q.1]))).mpr p.2
  let p' : Bp T := ⟨p.1, hdet⟩
  let JT : Form1 N (SequenceAverages.N0 T) := J
  have hlocal (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : J i x ≠ 0) :
      bc T.toDomSeq x = p.1 := by
    have hbS : bc S.toDomSeq x = p.1 := by
      by_contra hh
      exact hx (hsrc i x hh)
    have h : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = p := Subtype.ext hbS
    have hnear := blkI_ne_near hM hR hqt (inF_near hM hR hqt) (x := x) (by simp [blkI, h, hp])
    exact (bc_local_eq hM hR hqt hme heM hnear).trans hbS
  have hnorm : nrmB1 T JT p' ≤ 4 * H := by
    unfold nrmB1
    calc
      _ ≤ ∑ _i : Fin 4, H := Finset.sum_le_sum fun i _ =>
        nrmB_le_of (S := T) (v := JT i) (y := p') hH (fun x _ => hJ i x)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hzero (y : Bp T) (hy : y ≠ p') : nrmB1 T JT y = 0 := by
    unfold nrmB1
    refine Finset.sum_eq_zero fun i _ =>
      le_antisymm (nrmB_le_of (S := T) (v := JT i) (y := y) le_rfl (fun x hx => ?_)) (nrmB_nonneg _ _)
    have hbc := bc_of_mem_blk T.toDomSeq y.2 hx
    have hf : J i x = 0 := by
      by_contra hh
      exact hy (Subtype.ext (hbc.symm.trans (hlocal i x hh)))
    exact (norm_eq_zero.mpr (show JT i x = 0 from hf)).le
  have hbd := vector_dirichlet_transposed_projection_commutator_bound hG hM hR hme heM hD q hq
    U J hBv hBg hb (by positivity : 0 ≤ 4 * H) hρ hγ hγρ hc hC₁ hprof hγS
    hρ' hF hε hsum hQ p' hnorm hzero k z
  refine hbd.trans ?_
  have hd : S.dF z p.1 ≤ T.dF z p'.1 :=
    dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) z p.1
  have hx := S.dF_triangle (bc S.toDomSeq z) z p.1
  have hb := dF_bc_le (S := S) z
  rw [S.dF_comm z (bc S.toDomSeq z)] at hb
  have ht : S.dF (bc S.toDomSeq z) p.1 ≤ 2 + T.dF z p'.1 := by linarith
  have hE : Real.exp (-(ρ / 16 * T.dF z p'.1)) ≤
      Real.exp (2 * (ρ / 16)) * Real.exp (-(ρ / 16 * S.dF (bc S.toDomSeq z) p.1)) := by
    rw [← Real.exp_add]
    have hw := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ρ / 16)
    exact Real.exp_le_exp.mpr (by linarith only [hw])
  have hmax : (0 : ℝ) ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
  have hgap := sub_pos.mpr hγS
  let K := (776 * max C₁ 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
    (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
  let A := (2 * Real.sqrt N * Bv * Real.exp (2 * ρ) * (T.L : ℝ) ^ 2) *
    (SequenceAverages.a0 T ^ 2 * c * (T.L : ℝ) ^ 4 * (b * K * Real.exp (4 * γ) * (4 * H))) * c
  have hA : 0 ≤ A := by dsimp only [A, K]; positivity
  change A * Real.exp (-(ρ / 16 * T.dF z p'.1)) ≤
    A * (Real.exp (2 * (ρ / 16)) * Real.exp (-(ρ / 16 * S.dF (bc S.toDomSeq z) p.1)))
  exact mul_le_mul_of_nonneg_left hE hA

end WalkLocal
end CoreLean
