import CoreLean.RetainedLandauOperatorsGauge

/-! The average of a gauge direction in the retained Landau problem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  MultiscaleAverages RelativeAverage LevelsBridge SFBounds PairConcrete LatticePaths
  BlockPaths BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {h m k : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Lℂ" => (((2 * h + 1 : ℕ) : ℂ))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
-- Only the derivatives in the averaging cone enter the induction.
/-- Composite vector averaging intertwines the covariant gradient with
the composite scalar average, in the units of the fine lattice. -/
theorem retained_landau_Qcomp_Dfine
    (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (V : Config N (nn h m k 0))
    (u : Form0 N (nn h m k 0)) :
    ∀ j ≤ k, ∀ i y, SFCov.QGood1 h m k V j i y →
      Qcomp h m k (fun _ => True) logM V j (Dfine V u) i y =
        (Lℂ ^ j)⁻¹ • Dfine (Mpow h m k (fun _ => True) logM V j)
          (Qpcomp h m k (fun _ => True) logM V j u) i y := by
  intro j
  induction j with
  | zero =>
      intro _ i y _
      simp only [Qcomp_zero, LinearMap.id_apply, Mpow, Qpcomp, pow_zero, _root_.inv_one, one_smul]
  | succ j ih =>
      intro hj i y hgood
      obtain ⟨hg, hg', hl, hrec⟩ := hgood
      let Vj := Mpow h m k (fun _ => True) logM V j
      let uj := Qpcomp h m k (fun _ => True) logM V j u
      let w := up h m k j y
      have hloc : Qlin Vj w i h (Qcomp h m k (fun _ => True) logM V j (Dfine V u)) =
          Qlin Vj w i h ((Lℂ ^ j)⁻¹ • Dfine Vj uj) :=
        Qlin_box' _ (by have := hn j; omega) fun r z hb =>
          ih (by omega) r z (hrec r z hb)
      have hplus : cPlus w i h = up h m k j (y + unit _ i) :=
        SFCov.ofs_up_single h m k j (by omega) y i
      rw [Qcomp_succ, LinearMap.comp_apply, Qstep_apply]
      change Qlin Vj w i h (Qcomp h m k (fun _ => True) logM V j (Dfine V u)) = _
      rw [hloc, map_smul, Qlin_D hg hg' hl uj, smul_smul, hplus, pow_succ]
      simp only [Dfine, Mpow, Mcfg_LogM, Qpcomp_succ, LinearMap.comp_apply, QpStep_apply, Vj, uj, w]
      rw [mul_inv_rev, mul_comm Lℂ⁻¹]

variable [NeZero N] {S : SeqDom}

/-- The two endpoint values of a coarse-kernel scalar average determine
whether the vector average of its gradient vanishes. -/
theorem retained_landau_Qseq_gradient_of_endpoints
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (V : Config N (SequenceAverages.N0 S)) (u : Form0 N (SequenceAverages.N0 S))
    (hGood : ∀ c : LBond S,
      SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1))
    (hEndpoints : ∀ c : LBond S,
      let x := crd S c.scale c.1.2.1
      let Uc := Qpcomp (hS S) S.mT S.k (fun _ => True) logM V c.scale u
      Uc x = 0 ∧ Uc (x + unit _ c.1.2.2) = 0) :
    Qseq S (fun _ => True) logM V (D0L (aC S) V u) = 0 := by
  have hD : D0L (aC S) V u = (aC S)⁻¹ • Dfine V u := by
    funext i x
    rfl
  rw [hD, map_smul]
  suffices hzero : Qseq S (fun _ => True) logM V (Dfine V u) = 0 by rw [hzero, smul_zero]
  funext c
  change Qcomp (hS S) S.mT S.k (fun _ => True) logM V c.scale (Dfine V u)
    c.1.2.2 (crd S c.scale c.1.2.1) = (0 : Mat)
  rw [retained_landau_Qcomp_Dfine hn V u c.scale c.property.1 _ _ (hGood c)]
  obtain ⟨ha, hb⟩ := hEndpoints c
  simp [Dfine, ha, hb, Ad]

private lemma retained_ups_injective (S : SeqDom) :
    ∀ j ≤ S.k, Function.Injective (SFCov.ups (hS S) S.mT S.k j)
  | 0, _ => fun _ _ e => e
  | j + 1, hj => (retained_ups_injective S j (by omega)).comp
      (up_injective (hS S) S.mT S.k j (by omega))

private lemma retained_ups_ofs (S : SeqDom) :
    ∀ j ≤ S.k, ∀ (x : Site (nn (hS S) S.mT S.k j)) (w : Fin 4 → ℤ),
      SFCov.ups (hS S) S.mT S.k j (ofs x w) =
        ofs (SFCov.ups (hS S) S.mT S.k j x) (fun i => (S.L : ℤ) ^ j * w i)
  | 0, _, x, w => by simp [SFCov.ups]
  | j + 1, hj, x, w => by
      simp only [SFCov.ups]
      rw [up_ofs _ _ _ _ (by omega), retained_ups_ofs S j (by omega)]
      have hL : AxialStraightLattice.Lz (hS S) = (S.L : ℤ) := Lz_hS S
      simp only [hL, pow_succ, mul_assoc]

private theorem retained_landau_Qpcomp_zero_on_layer (S : SeqDom)
    (V : Config N (SequenceAverages.N0 S)) {u : Form0 N (SequenceAverages.N0 S)}
    (hQ : Qpseq S (fun _ => True) logM V u = 0) {j : ℕ} (hj : j ≤ S.k)
    {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Γ j) :
    Qpcomp (hS S) S.mT S.k (fun _ => True) logM V j u (crd S j y) = 0 :=
  congrFun hQ (⟨(j,y),hj,hy⟩ : BPt S)

private lemma retained_block_offset_center (S : SeqDom) {j : ℕ} (hj : j + 1 ≤ S.k)
    {x : Site (SequenceAverages.N0 S)} (hx : Blocks.InLat S.L (j + 1) x)
    (p : Pts (hS S)) :
    let z := ofs x (fun i => (S.L : ℤ)^j * offP (hS S) p i)
    Blocks.InLat S.L j z ∧ Blocks.cen S.L (j + 1) z = x := by
  intro z
  have hLat : Blocks.InLat S.L j z := by
    intro i
    have hxi : Blocks.IsMul (S.L ^ j) (x i) := by
      have h := hx i
      rw [pow_succ] at h
      exact h.of_mul
    obtain ⟨a, ha⟩ := hxi
    refine ⟨a + offP (hS S) p i, ?_⟩
    simp only [z, ofs, Pi.add_apply, ha]
    push_cast
    ring
  refine ⟨hLat, ?_⟩
  funext i
  symm
  apply Blocks.eq_cen1 S.L_odd
    (show S.L ^ (j + 1) ∣ SequenceAverages.N0 S by rw [NF_eq_mul S hj]; exact dvd_mul_right _ _) (hx i)
  have hoff : (offP (hS S) p i).natAbs ≤ hS S := by
    have hp := offP_inM (hS S) p i
    have hi : (((offP (hS S) p i).natAbs : ℕ) : ℤ) ≤ hS S := by
      rw [Int.natCast_natAbs]
      exact abs_le.mpr hp
    exact_mod_cast hi
  have hhalf : S.L ^ j * hS S ≤ Blocks.half S.L (j + 1) := by
    have hp := Blocks.two_half_add_one S.L_odd (j + 1)
    rw [pow_succ, L_eq S] at hp
    have hp' : S.L ^ j * (2 * hS S + 1) = 2 * (S.L ^ j * hS S) + S.L ^ j := by ring
    have hpos : 0 < S.L ^ j := pow_pos S.Lpos _
    have hp'' : 2 * Blocks.half S.L (j + 1) + 1 = 2 * (S.L ^ j * hS S) + S.L ^ j := by
      calc _ = S.L ^ j * (2 * hS S + 1) := by simpa only [← L_eq S, ← pow_succ] using hp
           _ = _ := hp'
    omega
  have e : z i - x i = (((S.L : ℤ)^j * offP (hS S) p i : ℤ) : ZMod (SequenceAverages.N0 S)) := by
    simp [z, ofs]
  rw [e]
  have h : Blocks.cd ((((S.L : ℤ)^j * offP (hS S) p i) : ℤ) : ZMod (SequenceAverages.N0 S)) ≤
      ((S.L : ℤ)^j * offP (hS S) p i).natAbs := Blocks.cd_intCast_le _
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
  exact h.trans ((Nat.mul_le_mul_left _ hoff).trans hhalf)

/-- A block outside the next domain averages only lower-scale
determining values when it lies inside the present domain. -/
theorem retained_landau_Qpcomp_zero_on_outside_cell (S : SeqDom)
    (V : Config N (SequenceAverages.N0 S)) {u : Form0 N (SequenceAverages.N0 S)}
    (hQ : Qpseq S (fun _ => True) logM V u = 0) {j : ℕ} (hj : j + 1 ≤ S.k)
    {y : Tor (ellT S.L S.mT)} (hyT : y ∈ S.TL (j + 1)) (hy : y ∉ S.Ω (j + 1))
    (hBlock : S.Δy (j + 1, y) ⊆ S.Ω j) :
    Qpcomp (hS S) S.mT S.k (fun _ => True) logM V (j + 1) u (crd S (j + 1) y) = 0 := by
  have hy₀ : y ∈ S.TL 0 := T_zero_of_mem S hyT
  rw [SeqDom.TL, ← range_emb (N := SequenceAverages.N0 S) S.Lpos (N0_eq S)] at hy₀
  obtain ⟨x, rfl⟩ := hy₀
  have hx : Blocks.InLat S.L (j + 1) x := (inLat_iff S.Lpos (N0_eq S) x).2 hyT
  rw [Qpcomp_succ, LinearMap.comp_apply, QpStep_apply, blockAvg]
  suffices hSum : (∑ p : Pts (hS S),
      Ad (trans (Mpow (hS S) S.mT S.k (fun _ => True) logM V j)
        (up (hS S) S.mT S.k j (crd S (j + 1) (S.ef x))) (hS S) p)
        (Qpcomp (hS S) S.mT S.k (fun _ => True) logM V j u
          (ofs (up (hS S) S.mT S.k j (crd S (j + 1) (S.ef x))) (offP (hS S) p)))) = 0 by
    rw [hSum, smul_zero]
  refine Finset.sum_eq_zero fun p _ => ?_
  let z := ofs x (fun i => (S.L : ℤ)^j * offP (hS S) p i)
  have ⟨hzT, hzC⟩ := retained_block_offset_center S hj hx p
  change Blocks.InLat S.L j z at hzT
  change Blocks.cen S.L (j + 1) z = x at hzC
  have hzΩ : S.ef z ∈ S.Ω j := hBlock (S.mem_Δy.mpr
    ⟨hzC ▸ S.ef_mem_Δ_cen (j + 1) z, S.ef_mem_TL0 z⟩)
  have hzNext : S.ef z ∉ S.Ω (j + 1) := by
    intro hz
    exact hy (hzC ▸ (S.mem_iff_cen hj z).1 hz)
  have hEq : crd S j (S.ef z) =
      ofs (up (hS S) S.mT S.k j (crd S (j + 1) (S.ef x))) (offP (hS S) p) := by
    apply retained_ups_injective S j (by omega)
    rw [ups_crd_ef S (by omega) hzT, retained_ups_ofs S j (by omega)]
    have hup : SFCov.ups (hS S) S.mT S.k j
        (up (hS S) S.mT S.k j (crd S (j + 1) (S.ef x))) = x :=
      ups_crd_ef S hj hx
    rw [hup]
  rw [← hEq, retained_landau_Qpcomp_zero_on_layer S V hQ (by omega)
    (show S.ef z ∈ S.Γ j from ⟨⟨hzΩ, S.ef_mem_TL_of hzT⟩, hzNext⟩)]
  simp [Ad]

private lemma retained_crd_bend (S : SeqDom) (c : LBond S) :
    crd S c.scale (S.bend c.scale c.1.2.1 c.1.2.2) =
      crd S c.scale c.1.2.1 + unit _ c.1.2.2 := by
  let j := c.scale
  let i := c.1.2.2
  let x := initialFine S c
  have hj : j ≤ S.k := c.property.1
  have hLat : Blocks.InLat S.L j x := initialFine_inLat S c
  have hEx : S.ef x = c.1.2.1 := ef_initialFine S c
  have hEy : S.ef (ynext S j x i) = S.bend j c.1.2.1 i := by rw [← hEx, bend_ef]
  apply retained_ups_injective S j hj
  rw [← hEy, ← hEx, ups_crd_ef S hj (inLat_ynext S hLat i)]
  have he : ∀ z : Site (nn (hS S) S.mT S.k j),
      z + unit _ i = ofs z (Pi.single i (1 : ℤ)) := by
    intro z
    funext r
    by_cases hi : r = i
    · subst hi; simp [ofs, unit]
    · simp [ofs, unit, Pi.single_eq_of_ne hi]
  rw [he, retained_ups_ofs S j hj, ups_crd_ef S hj hLat]
  funext r
  by_cases hr : r = i
  · subst hr
    simp [ynext, ofs, unit]
  · simp [ynext, ofs, unit, Pi.single_eq_of_ne hr]

private theorem retained_landau_Qpcomp_zero_at_cell_center (S : SeqDom)
    (V : Config N (SequenceAverages.N0 S)) {u : Form0 N (SequenceAverages.N0 S)}
    (hQ : Qpseq S (fun _ => True) logM V u = 0) {j : ℕ} (hj : j ≤ S.k)
    {z : Tor (ellT S.L S.mT)} (hzT : z ∈ S.TL j) (hz' : z ∉ S.Ω (j + 1))
    (hBlock : S.Δy (j,z) ⊆ S.Ω (j - 1)) :
    Qpcomp (hS S) S.mT S.k (fun _ => True) logM V j u (crd S j z) = 0 := by
  by_cases hz : z ∈ S.Ω j
  · exact retained_landau_Qpcomp_zero_on_layer S V hQ hj ⟨⟨hz,hzT⟩,hz'⟩
  · cases j with
    | zero => exact (hz (by rw [S.Ω_zero]; trivial)).elim
    | succ j =>
        exact retained_landau_Qpcomp_zero_on_outside_cell S V hQ hj hzT hz (by simpa using hBlock)

set_option maxRecDepth 4096 in
/-- The vector average kills every gradient of a scalar field in the
coarse kernel. This includes bonds crossing adjacent layers. -/
theorem retained_landau_Qseq_gradient_zero
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (V : Config N (SequenceAverages.N0 S)) (u : Form0 N (SequenceAverages.N0 S))
    (hGood : ∀ c : LBond S,
      SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1))
    (hQ : Qpseq S (fun _ => True) logM V u = 0) :
    Qseq S (fun _ => True) logM V (D0L (aC S) V u) = 0 := by
  apply retained_landau_Qseq_gradient_of_endpoints hn V u hGood
  intro c
  let j := c.scale
  let i := c.1.2.2
  let x := c.1.2.1
  let y := S.bend j x i
  have hc : S.IsLayerBond j x i := by
    unfold SeqDom.IsLayerBond
    rw [bend_eq_step]
    exact c.property.2
  have hj : j ≤ S.k := c.property.1
  have hyT : y ∈ S.TL j := S.bend_mem hc.1 i
  have hMinus := retained_landau_Qpcomp_zero_at_cell_center S V hQ hj hc.1 hc.2.2.1
    (fun z hz => S.layer_bonds_ii hRM hc (Or.inl hz))
  have hPlus := retained_landau_Qpcomp_zero_at_cell_center S V hQ hj hyT hc.2.2.2
    (fun z hz => S.layer_bonds_ii hRM hc (Or.inr hz))
  exact ⟨hMinus, (congrArg (Qpcomp (hS S) S.mT S.k (fun _ => True) logM V j u)
    (retained_crd_bend S c)).symm.trans hPlus⟩

end

end CoreLean.WalkLocal
