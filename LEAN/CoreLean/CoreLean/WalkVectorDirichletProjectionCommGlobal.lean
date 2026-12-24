module

public import CoreLean.WalkVectorDirichletProjectionComm
public import CoreLean.WalkClippedVectorProfiles
public import CoreLean.WalkVectorDirichletNorms

@[expose] public section

/-! The local projection commutator in the forward retained vector factor. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The local projected gradient cannot read a scalar value outside
its Dirichlet domain. -/
theorem vectorDirichletDP_zero (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (D : Set (Site (SequenceAverages.N0 T))) (J : Form1 N (SequenceAverages.N0 T))
    (i : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∉ D) (hx' : x + unit _ i ∉ D) :
    vectorDirichletDP hG T U D J i x = 0 := by
  let a : ℂ := SequenceAverages.a0 T
  let W := PsD T hG (fun _ => True) (fun v => LogM (v : Mat)) U 1 D (Ds1L a U J)
  have hW : piF0 hG D W = W := by
    dsimp only [W, PsD, Xop_apply, Gp]
    exact P_cinv (piF0_idem hG D) _
  have hw (z : Site (SequenceAverages.N0 T)) (hz : z ∉ D) : W z = 0 := by
    rw [← congrFun hW z]
    change D.indicator (fun t => piProj hG (W t)) z = 0
    exact Set.indicator_of_notMem hz _
  change Dfw a U i W x = 0
  simp [Dfw, hw _ hx, hw _ hx', Ad]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

/-- Beyond the local sequence's cutoff region both terms of the
projection commutator vanish. -/
theorem vector_dirichlet_projection_commutator_zero_far
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (J : Forms) (i : Fin 4) (x : Fine)
    (hx : 10 * sM S q.1 < dist (S.ef x) (cubeC hM hR (q := q))) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let Q : Op := vectorDirichletDP hG T U C
    let H : Op := HL (hWDir S hM hR hD q)
    (Q (H J) - H (Q J)) i x = 0 := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let Q : Op := vectorDirichletDP hG T U C
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  let c := cubeC (S := S) hM hR (q := q)
  let s := sM S q.1
  have hs : 0 < s := sM_pos (S := S) q.1
  have hη := eta_pos (k := S.k) S.Lpos
  have hr := rho_zero_add_le hM hR hme heM (r := 0) hqt
  norm_num at hr
  have hnearC (z : Fine) (hz : z ∈ C) : dist (S.ef z) c ≤ (cubeLoc hM hR hme heM (r := 0) hqt).ρ 0 := by
    dsimp only [C, scalarCubeDir] at hz
    rw [dite_eq_left hq] at hz
    exact hz.2
  have hxC : x ∉ C := by
    intro hh
    have hn := hnearC x hh
    change 10 * s < dist (S.ef x) c at hx
    linarith only [hn, hx, hr, hη.le, hs.le]
  have hxC' : x + unit _ i ∉ C := by
    intro hh
    have hn := hnearC (x + unit _ i) hh
    have hd : dist (S.ef x) (S.ef (x + unit _ i)) ≤ eta S.L S.k := by
      rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), Blocks.dinf_comm]
      have hb : (Blocks.dinf (x + unit _ i) x : ℝ) ≤ 1 := by exact_mod_cast dinf_add_unit x i
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb hη.le
    have ht := dist_triangle (S.ef x) (S.ef (x + unit _ i)) c
    change 10 * s < dist (S.ef x) c at hx
    linarith only [hn, hd, ht, hx, hr, hη.le, hs.le]
  change Q (H J) i x - (h x : ℂ) • Q J i x = 0
  have h0 : Q (H J) i x = 0 := vectorDirichletDP_zero hG T U C (H J) i x hxC hxC'
  have h1 : Q J i x = 0 := vectorDirichletDP_zero hG T U C J i x hxC hxC'
  rw [h0, h1, smul_zero, sub_zero]
-- Measure the intermediate Green field on the local blocks, including at the boundary.
/-- The forward projection commutator on a single original source
block has an inverse-large-block bound on every output bond. The
projection coefficient is given in units of the fine spacing. -/
theorem vector_dirichlet_projection_commutator_global
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (J : Forms) (p : Bp S) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hsrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0)
    {b Bv Bg C ρ γ c : ℝ} (hb : 0 ≤ b) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hc : 0 ≤ c)
    (hC₀ : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hγρ : γ ≤ ρ / 2)
    (hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ γ / 2) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    let Q : Op := vectorDirichletDP hG T U D
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let k := 776 * max C 3 * S.L + 3
    ρ ≤ 7 / 8 * dsf1 T N → ClippedVectorKernel T U F Bv Bg →
    2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8 →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c) →
    BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ
      ((SequenceAverages.a0 T ^ 2)⁻¹ * b) (-2) ρ →
    ∀ i x, ‖(Q (H (F (H J))) - H (Q (F (H J)))) i x‖ ≤
      (16 * c * (S.L : ℝ) ^ 4 * Real.sqrt N * b * Bv * k * Real.exp (5 * (ρ + γ)) / γ /
        (S.L : ℝ) ^ S.mM) * Real.exp (-(ρ / 4 * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  dsimp only
  intro hρv hkernel hε hsum hQ i x
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let Q : Op := vectorDirichletDP hG T U (scalarCubeDir (S := S) hM hR hme heM hD q)
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let V := F (H J)
  let a := SequenceAverages.a0 T
  let L := (S.L : ℝ)
  let M := L ^ S.mM
  let k := 776 * max C 3 * L + 3
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let K := k * L ^ 2 / M * (Real.exp γ / (γ - ε))
  have ha : 0 < a := SequenceAverages.a0_pos T
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hL _
  have hk : 0 ≤ k := by
    have hm3 : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    dsimp only [k]
    positivity
  have hRHS : 0 ≤ (16 * c * L ^ 4 * Real.sqrt N * b * Bv * k * Real.exp (5 * (ρ + γ)) / γ / M) *
      Real.exp (-(ρ / 4 * S.dF (bc S.toDomSeq x) p.1)) * m := by positivity
  change ‖(Q (H V) - H (Q V)) i x‖ ≤ _
  by_cases hfar : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 10 * sM S q.1
  swap
  · rw [vector_dirichlet_projection_commutator_zero_far hG hM hR hme heM hD U q hq V i x
      (lt_of_not_ge hfar), norm_zero]
    exact hRHS
  have hsource (j : Fin 4) (z : Fine) (hz : H J j z ≠ 0) : h z ≠ 0 ∧ bc S.toDomSeq z = p.1 := by
    change (h z : ℂ) • J j z ≠ 0 at hz
    refine ⟨fun he => hz (by simp [he]), ?_⟩
    by_contra he
    exact hz (by rw [hsrc j z he, smul_zero])
  by_cases hp : p ∈ ptsB hM hR q
  swap
  · have hzero : H J = 0 := by
      funext j z
      by_contra hz
      obtain ⟨hh, hp'⟩ := hsource j z hz
      exact hp ((Subtype.ext hp' : (⟨bc S.toDomSeq z, bc_mem_detB S z⟩ : Bp S) = p) ▸
        dir_cutoff_block_mem hM hR hD hh)
    have hv : V = 0 := by dsimp only [V]; rw [hzero, map_zero]
    rw [hv]
    simpa only [map_zero, sub_self, Pi.zero_apply, norm_zero] using hRHS
  have hnear (z : Fine) (hz : bc S.toDomSeq z = p.1) :
      dist (S.ef z) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have hn := near_of_ptsQ hM hR hqt hM3 ((mem_ptsB hM hR).mp hp) hz
    linarith [sM_pos (S := S) q.1]
  have hdet : p.1 ∈ detB T.toDomSeq :=
    (detB_near_iff hM hR hqt hme heM (hnear _ (bc_of_detB S p.2))).mpr p.2
  let p' : Bp T := ⟨p.1, hdet⟩
  let y : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
  let JT : Form1 N (SequenceAverages.N0 T) := H J
  let FT : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := F
  have hnorm (j : Fin 4) (z : Site (SequenceAverages.N0 T)) : ‖JT j z‖ ≤ m := by
    have hh : h z ∈ Set.Icc (0 : ℝ) 1 :=
      (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
    change ‖(h z : ℂ) • J j z‖ ≤ m
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh.2).trans (hJ j z)
  have hs (j : Fin 4) (z : Site (SequenceAverages.N0 T)) (hz : bc T.toDomSeq z ≠ p'.1) : JT j z = 0 := by
    by_contra hh
    have hbc := (hsource j z hh).2
    exact hz ((bc_local_eq hM hR hqt hme heM (hnear z hbc)).trans hbc)
  have hV := (clipped_vector_site_profiles T U FT hBv hBg hρ hρv hkernel p' JT hm hnorm hs).1
  let B := 8 * Real.sqrt N * a ^ 2 * Bv * m * Real.exp (4 * ρ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hVb (z : Bp T) : nrmB1 T V z ≤ B * aB T z ^ (2 : ℤ) * Real.exp (-(ρ * dB T z p')) := by
    change nrmB1 T (FT JT) z ≤ _
    let B' := 2 * Real.sqrt N * a ^ 2 * Bv * m * Real.exp (4 * ρ) *
      aB T z ^ (2 : ℤ) * Real.exp (-(ρ * dB T z p'))
    have hB' : 0 ≤ B' := by
      have hp := (zpow_pos (aB_pos T z) (2 : ℤ)).le
      dsimp only [B']
      positivity
    have hμ (j : Fin 4) : nrmB T (FT JT j) z ≤ B' := by
      refine nrmB_le_of (S := T) (v := FT JT j) (y := z) hB' fun v hv => ?_
      have hbc := bc_of_mem_blk T.toDomSeq z.2 hv
      have hsc := sc_bc T.toDomSeq v
      rw [hbc] at hsc
      have hd := dF_bc_le (S := T) v
      rw [hbc, T.dF_comm v z.1] at hd
      have ht := T.dF_triangle z.1 v p'.1
      have hE : Real.exp (-(ρ * T.dF v p'.1)) ≤
          Real.exp (2 * ρ) * Real.exp (-(ρ * dB T z p')) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        change -(ρ * T.dF v p'.1) ≤ 2 * ρ + -(ρ * T.dF z.1 p'.1)
        nlinarith [mul_le_mul_of_nonneg_left ht hρ, mul_le_mul_of_nonneg_left hd hρ]
      refine (hV j v).trans ?_
      rw [← hsc]
      have hn := mul_le_mul_of_nonneg_left hE (by positivity :
        0 ≤ a ^ 2 * ((T.L : ℝ) ^ T.toDomSeq.sc z.1) ^ 2 *
          (2 * Real.sqrt N * Bv * m * Real.exp (2 * ρ)))
      refine hn.trans_eq ?_
      dsimp only [B', aB]
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
        show Real.exp (4 * ρ) = Real.exp (2 * ρ) * Real.exp (2 * ρ) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
    unfold nrmB1
    calc
      _ ≤ ∑ _i : Fin 4, B' := Finset.sum_le_sum fun j _ => hμ j
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; dsimp [B, B']; ring
  have hgap : 0 < γ - ε := by change ε ≤ γ / 2 at hγS; linarith
  have hCvar := vector_dirichlet_local_projection_commutator_bound hM hR hme heM hD hG
    U q hq J x hfar i (by positivity : 0 ≤ (a ^ 2)⁻¹ * b) hB hC₀ hC hρ hγ.le hγρ
    (by linarith : ε < γ) hε hsum y p' (mem_blk_bc T x) hQ hVb
  have hd : S.dF (bc S.toDomSeq x) p.1 ≤ 4 + dB T y p' := by
    have h₁ := dF_bc_le (S := S) x
    rw [S.dF_comm x (bc S.toDomSeq x)] at h₁
    have h₂ := (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) x y.1).trans (dF_bc_le (S := T) x)
    change S.dF x y.1 ≤ 2 at h₂
    have h₃ := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 p.1
    have h₄ := S.dF_triangle (bc S.toDomSeq x) x p.1
    have h₅ := S.dF_triangle x y.1 p.1
    change S.dF y.1 p.1 ≤ dB T y p' at h₃
    linarith only [h₁, h₂, h₃, h₄, h₅]
  have hdecay : Real.exp (-(ρ / 4 * dB T y p')) ≤
      Real.exp ρ * Real.exp (-(ρ / 4 * S.dF (bc S.toDomSeq x) p.1)) := by
    rw [← Real.exp_add]
    have he := mul_le_mul_of_nonneg_left hd (show 0 ≤ ρ / 4 by positivity)
    exact Real.exp_le_exp.mpr (by linarith only [he])
  have hK : K ≤ k * L ^ 2 / M * (Real.exp γ * (2 / γ)) := by
    change ε ≤ γ / 2 at hγS
    have hi : (γ - ε)⁻¹ ≤ 2 / γ := by
      rw [← one_div]
      apply (div_le_div_iff₀ hgap hγ).2
      linarith
    dsimp only [K]
    rw [div_eq_mul_inv (Real.exp γ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le) (by positivity)
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  refine hCvar.trans ?_
  change c * L ^ 2 * ((a ^ 2)⁻¹ * b * K * Real.exp (4 * γ) * B) *
    Real.exp (-(ρ / 4 * dB T y p')) ≤ _
  calc
    _ ≤ c * L ^ 2 * ((a ^ 2)⁻¹ * b * (k * L ^ 2 / M * (Real.exp γ * (2 / γ))) * Real.exp (4 * γ) * B) *
          (Real.exp ρ * Real.exp (-(ρ / 4 * S.dF (bc S.toDomSeq x) p.1))) := by gcongr
    _ = _ := by
      dsimp only [B]
      let R := (16 * c * L ^ 4 * Real.sqrt N * b * Bv * k * Real.exp (5 * (ρ + γ)) / γ / M) *
        Real.exp (-(ρ / 4 * S.dF (bc S.toDomSeq x) p.1)) * m
      change _ = R
      have hE : Real.exp (5 * (ρ + γ)) = Real.exp (4 * ρ) * Real.exp ρ * Real.exp γ * Real.exp (4 * γ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have ha' : (a ^ 2)⁻¹ * a ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha.ne')
      calc
        _ = ((a ^ 2)⁻¹ * a ^ 2) * R := by dsimp only [R]; rw [hE]; ring
        _ = _ := by rw [ha', one_mul]

end WalkLocal
end CoreLean
