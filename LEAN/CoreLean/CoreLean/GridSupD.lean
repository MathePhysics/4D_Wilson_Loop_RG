module

public import CoreLean.FamE
public import CoreLean.GridSupTFam

@[expose] public section

/-! # The family `fac·𝒟G'_ω` under grid maps

The walk term `G'_ω = h₀G₀h₀ ∏ K'(h_q)G_qh_q` applies the commutator `K'(h) = hΔ - Δh` outside `G_q`, so its factors are
not cut off by `h_q`; they vanish only a block width away from the support of `h_q`. `DeltaS_zero_of_box`: `Δ'_𝖺(𝐔)f`
vanishes at `z` when `f` vanishes on the box of the radius `2 half + 1` around `z`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths SmallFieldDecay SmallFieldBlocks Blocks WalkLocal WalkFamilies WalkBridge RetainedUnit
  CompressedInverse

variable {N : ℕ}

/-- **`Δ'_𝖺(𝐔)f` vanishes where `f` vanishes on the box of the block and the unit box.** -/
lemma DeltaS_zero_of_box {n : ℕ} [NeZero n] (D : DomSeq n) (U : Config N n)
    (W : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : Site n → Matrix (Fin N) (Fin N) ℂ) (z : Site n)
    (hn : 2 * (2 * (half D.L (D.sc z) : ℤ) + 1) < (n : ℤ))
    (hf : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * (half D.L (D.sc z) : ℤ) + 1) → f (ofs z w) = 0) :
    DeltaS D U W f z = 0 := by
  have hodd : 2 * half D.L (D.sc z) + 1 = D.L ^ D.sc z := two_half_add_one D.L_odd _
  have hh : 2 * (half D.L (D.sc z) : ℤ) < (n : ℤ) := by omega
  have h0 : (0 : ℤ) ≤ (half D.L (D.sc z) : ℤ) := by positivity
  have key := DeltaS_agree D D U U W W 0 f z z (fun v _ μ => rfl)
    (fun v hv => hf v fun i => (hv i).trans (by omega)) rfl rfl (fun v _ => rfl) (fun v hv => ?_) rfl
  · rw [key, map_zero]
    rfl
  · -- the block of `z`
    set o : Fin 4 → ℤ := fun i => (bc D z i - z i).valMinAbs with ho
    have hob : ∀ i, |o i| ≤ (half D.L (D.sc z) : ℤ) := fun i => abs_vma_cen_sub D.L (D.sc z) hodd hh z i
    have e : bc D z = ofs z o := ofs_vma z (bc D z)
    rw [e, ofs_ofs]
    refine (hf _ fun i => ?_).trans rfl
    rw [Pi.add_apply]
    have := hob i
    have := hv i
    exact (abs_add_le _ _).trans (by omega)

namespace WGrid

open WalkLocal WalkFamilies WalkBridge CompressedInverse RetainedUnit

variable (G : WGrid)

/-- **The cut-offs of a cube with `CubeOK` and of its image agree at matching sites** where either does not vanish. -/
lemma hmapH {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    ∀ z ∈ G.X, hWDir _ G.hM G.hR G.hD q z ≠ 0 ∨ hWDir _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.map z) ≠ 0 →
      hWDir _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.map z) = hWDir _ G.hM G.hR G.hD q z := by
  obtain ⟨hInD, -, hqn, href, hci, hbig⟩ := hq
  intro z hzX hz
  have hze : z ∈ enl q 0 := by
    rcases hz with h1 | h1
    · exact hWDir_ne_enl G.hD q h1
    · exact (G.τ.mem_enl_map G.hk G.hL rfl q (by omega) href hci 0 hzX).2 (hWDir_ne_enl G.hD' _ h1)
  exact G.hpu q hInD hqn (fun w hw => (hbig w hw).1) z hzX hze

/-- **The local Green function of a cube with `CubeOK` under the transport on its ball.** -/
theorem G_map {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q))
        (G.τ.transportL (G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq)
          (cubeC G.hM G.hR (q := q))).ρ 0)) g) =
      G.τ.transportL (G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0))
        (cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD q)) (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q) g) := by
  obtain ⟨e1, e2, e3, e4⟩ := G.dir_op_eq hq
  by_cases hK : IsUnit (ckern (piD (G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq)
        (cubeC G.hM G.hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq U
        (SFBounds.Wf (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom U)))
  · obtain ⟨h1, h2, hqn, href, hci, hbig⟩ := hq
    have hq : G.CubeOK U U' q := ⟨h1, h2, hqn, href, hci, hbig⟩
    have := G.hρB _ hqn
    have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
    have hG := Gcube_map G.τ G.hk G.hL rfl G.hme G.heM G.heM' q (by omega)
      (by have := G.hjk; show (q.1 : ℕ) + 1 ≤ G.S.k; omega) (G.hjT hq) (G.hjT' hq) href hci G.hDcorr U U'
      (fun x hx i _ _ => G.hcorr x ((G.ball_map hq (G.hjT hq)).1 hx) i)
      (G.hsmall q _ hqn) (G.hsmall' q _ hqn) (G.Rd q.1) (G.R q.1) (G.hRd q _ hqn) (fun j' hj => G.hRR _ hqn j' hj)
      (cubeSpec_sc_le G.hD G.hme G.heM h1 (G.hjT hq))
      (fun w hw => hbig w fun i => (hw i).trans (G.hρB _ hqn)) (by have := G.hNB _ hqn; omega)
      (by have := G.hNB' _ hqn; omega)
      hK (G.hK' hq hK) g
    have z := congrArg₂ cinv (congrArg piD e1) e2
    have z' := congrArg₂ cinv (congrArg piD e3) e4
    rw [z, z']
    exact hG.symm
  · have z := (congrArg₂ cinv (congrArg piD e1) e2).trans (cinv_of_not_isUnit hK)
    have z' := (congrArg₂ cinv (congrArg piD e3) e4).trans (cinv_of_not_isUnit (fun h => hK (G.hK_iff hq h)))
    rw [z, z']
    simp only [LinearMap.zero_apply, map_zero]

/-- **The local Green function of a cube with `CubeOK` under the transport on a set which contains its Dirichlet set**:
the operator reads its argument on this set and has its values there. -/
theorem G_map_of_subset {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {B : Set (Site (SequenceAverages.N0 G.T))}
    (hB : G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0) ⊆ B)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q)) (G.τ.transportL B g) =
      G.τ.transportL B
        (cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD q)) (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q) g) := by
  obtain ⟨e1, -, e3, -⟩ := G.dir_op_eq hq
  obtain ⟨hcX, -, hc'⟩ := G.cb_map hq (G.hjT hq)
  have hG := G.G_map hq g
  generalize G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0) = D at hB e1 hcX hc' hG
  -- the two transports of `g` agree on the Dirichlet set of the image cube
  have h1 : piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)) (G.τ.transportL B g) =
      piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)) (G.τ.transportL D g) := by
    rw [e3]
    funext y
    rw [piD_apply, piD_apply]
    split_ifs with hy
    · obtain ⟨x, hx, rfl⟩ := hc' y hy
      rw [G.τ.transportL_map_mem _ (hcX hx) (hB hx), G.τ.transportL_map_mem _ (hcX hx) hx]
    · rfl
  -- the two transports of a function which vanishes off the Dirichlet set are equal
  have h2 : ∀ w : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ, (∀ z, z ∉ D → w z = 0) →
      G.τ.transportL D w = G.τ.transportL B w := fun w hw => by
    funext y
    by_cases hy : ∃ x ∈ G.X, G.τ.map x = y
    · obtain ⟨x, hx, rfl⟩ := hy
      by_cases hxD : x ∈ D
      · rw [G.τ.transportL_map_mem _ hx hxD, G.τ.transportL_map_mem _ hx (hB hxD)]
      · rw [G.τ.transportL_map_nmem _ hx hxD]
        by_cases hxB : x ∈ B
        · rw [G.τ.transportL_map_mem _ hx hxB, hw x hxD]
        · rw [G.τ.transportL_map_nmem _ hx hxB]
    · rw [G.τ.transportL_nmem _ fun ⟨x, hx, h⟩ => hy ⟨x, hx.2, h⟩,
        G.τ.transportL_nmem _ fun ⟨x, hx, h⟩ => hy ⟨x, hx.2, h⟩]
  have h3 := congrArg (cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)))
    (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q))) h1
  rw [cinv_P (piD_idem _), cinv_P (piD_idem _)] at h3
  refine h3.trans (hG.trans (h2 _ fun z hz => ?_))
  have h4 := congrFun (P_cinv (T := scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q)
    (piD_idem (scalarCubeDir G.hM G.hR G.hme G.heM G.hD q)) g) z
  rw [← h4, piD_apply]
  exact ite_eq_right_of_eq_false _ _ (eq_false (e1 ▸ hz))

end WGrid

namespace WGrid

open WalkLocal WalkFamilies WalkBridge CompressedInverse RetainedUnit

variable (G : WGrid)

/-- **The factor `K'(h)Gh` of a cube at matching sites**: at a site `z ∈ X` whose box of the radius `R` lies in `X` with
the configurations related by `τ`, the factor of `τ□` applied to the transport on `X` takes at `τ(z)` the value of the
factor of `□` at `z`. -/
theorem E_near {N : ℕ} [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {c : Cube G.T G.hM G.hR} (hc : G.CubeOK U U' c)
    {z : Site (SequenceAverages.N0 G.T)} (hzX : z ∈ G.X) {Rz : ℕ}
    (hRz : 2 * (Blocks.half G.S.L (G.T.toDomSeq.sc z) : ℤ) + (radW (SequenceAverages.hS G.S) (G.T.toDomSeq.sc z) : ℤ) +
      1 ≤ (Rz : ℤ))
    (hRzN : 4 * (Rz : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRzN' : 4 * (Rz : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (Rz : ℤ)) → ofs z w ∈ G.X ∧
      G.τ.CorrAt U U' (ofs z w))
    (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (WalksG.Kp (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U')) (hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm c)) *
        cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm c)))
          (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm c)) *
        hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm c)) (G.τ.transportL G.X v) (G.τ.map z) =
      (WalksG.Kp (DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U)) (hCDir (N := N) _ G.hM G.hR G.hD c) *
        cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD c)) (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U c) *
        hCDir (N := N) _ G.hM G.hR G.hD c) v z := by
  obtain ⟨hBX, hBmap, hB'⟩ := G.ball_map hc (G.hjT hc)
  obtain ⟨e1, -, -, -⟩ := G.dir_op_eq hc
  have hqn := hc.2.2.1
  set B := ballC c ((cubeSpec G.T G.e G.m' 0 G.hme G.heM c.1 (G.hjT hc) (cubeC G.hM G.hR (q := c))).ρ 0) with hB
  -- the supports of the cut-offs
  have hρ' : (cubeSpec G.T' G.e G.m' 0 G.hme G.heM' c.1 (G.hjT' hc) (cubeC G.hM' G.hR' (q := G.cm c))).ρ 0 =
      (cubeSpec G.T G.e G.m' 0 G.hme G.heM c.1 (G.hjT hc) (cubeC G.hM G.hR (q := c))).ρ 0 := by
    have := cubeSpec_rhoI (T := G.T) (T' := G.T') G.hk G.hL rfl G.hme G.heM G.heM' (G.hjT hc) (G.hjT' hc)
      (cubeC G.hM G.hR (q := c)) (cubeC G.hM' G.hR' (q := G.cm c)) (r := 0) 0
    simpa [rhoI] using this
  have hsupp : ∀ z, hWDir _ G.hM G.hR G.hD c z ≠ 0 → z ∈ B := fun z hz =>
    enl_zero_subset_ballC G.hme G.heM c (G.hjT hc) (hWDir_ne_enl G.hD c hz)
  have hsupp' : ∀ y, hWDir _ G.hM' G.hR' G.hD' (G.cm c) y ≠ 0 → ∃ x ∈ G.X, G.τ.map x = y := fun y hy => by
    have h1 := enl_zero_subset_ballC (r := 0) G.hme G.heM' (G.cm c) (G.hjT' hc) (hWDir_ne_enl G.hD' _ hy)
    have h2 : y ∈ ballC (hM := G.hM') (hR := G.hR') (G.cm c)
        ((cubeSpec G.T G.e G.m' 0 G.hme G.heM c.1 (G.hjT hc) (cubeC G.hM G.hR (q := c))).ρ 0) := by
      show dist _ _ ≤ _
      rw [← hρ']
      exact h1
    obtain ⟨x, hx, hxy⟩ := hB' y h2
    exact ⟨x, hBX hx, hxy⟩
  have hmap := G.hmapH hc
  -- the Green function applied to the cut-off argument
  have hg : cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm c)))
      (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm c))
      (hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm c) (G.τ.transportL G.X v)) =
      G.τ.transportL B (cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD c))
        (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U c) (hCDir (N := N) _ G.hM G.hR G.hD c v)) := by
    have hm : mulOp (hWDir _ G.hM' G.hR' G.hD' (G.cm c)) (G.τ.transportL G.X v) =
        G.τ.transportL B (mulOp (hWDir _ G.hM G.hR G.hD c) v) :=
      mul_transport G.τ (Y₁ := G.X) (Y₂ := B) _ _ (fun z hz => ⟨hBX (hsupp z hz), hsupp z hz, hBX (hsupp z hz)⟩)
        hsupp' hmap v
    rw [hCDir_eq_mulOp G.hD', hCDir_eq_mulOp G.hD, hm]
    exact G.G_map_of_subset hc (fun x hx => hx.2) _
  set g := cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD c)) (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U c)
    (hCDir (N := N) _ G.hM G.hR G.hD c v) with hgdef
  -- `g` vanishes off the ball
  have hgB : ∀ p, p ∉ B → g p = 0 := fun p hp => by
    have h1 := congrFun (P_cinv (T := scalarCubeOp G.hM G.hR G.hme G.heM G.hD U c)
      (piD_idem (scalarCubeDir G.hM G.hR G.hme G.heM G.hD c)) (hCDir (N := N) _ G.hM G.hR G.hD c v)) p
    rw [← hgdef, piD_apply, e1] at h1
    rw [← h1, ite_eq_right_of_eq_false _ _ (eq_false fun h => hp h.2)]
  -- the transport of `g` at the sites of `X`
  have hJg : ∀ p ∈ G.X, G.τ.transportL B g (G.τ.map p) = g p := fun p hp => by
    by_cases hpB : p ∈ B
    · exact G.τ.transportL_map_mem _ hp hpB
    · rw [G.τ.transportL_map_nmem _ hp hpB, hgB p hpB]
  have hmulp : ∀ p ∈ G.X, hWDir _ G.hM' G.hR' G.hD' (G.cm c) (G.τ.map p) = hWDir _ G.hM G.hR G.hD c p :=
    fun p hp => by
      by_cases h1 : hWDir _ G.hM G.hR G.hD c p ≠ 0 ∨ hWDir _ G.hM' G.hR' G.hD' (G.cm c) (G.τ.map p) ≠ 0
      · exact hmap p hp h1
      · push Not at h1
        rw [h1.1, h1.2]
  -- the global operators at `z` and `τ(z)`
  have hscz : G.T'.toDomSeq.sc (G.τ.map z) = G.T.toDomSeq.sc z := G.τ.sc_map G.hk G.hcorr hzX
  have hscn : G.T.toDomSeq.sc z ≤ G.n := walkSeq_sc_le G.S G.mw G.hmw G.hC z
  have hR0 : (0 : ℤ) ≤ (Rz : ℤ) := by positivity
  have hΔ1 := seq_DeltaS_pt_gen G.τ G.hk G.hL U U' g (G.τ.transportL B g) hzX hscz (by have h := walkSeq_sc_le G.S G.mw G.hmw G.hC z; omega) Rz hbox
    (fun w hw => hJg _ (hbox w hw).1) hRz (by omega) (by omega)
  have hΔ2 := seq_DeltaS_pt_gen G.τ G.hk G.hL U U' (mulOp (hWDir _ G.hM G.hR G.hD c) g)
    (mulOp (hWDir _ G.hM' G.hR' G.hD' (G.cm c)) (G.τ.transportL B g)) hzX hscz (by have h := walkSeq_sc_le G.S G.mw G.hmw G.hC z; omega) Rz hbox
    (fun w hw => by
      simp only [mulOp]
      rw [hJg _ (hbox w hw).1, hmulp _ (hbox w hw).1]) hRz (by omega) (by omega)
  simp only [mul_apply_eq_comp, WalksG.Kp, LinearMap.sub_apply]
  rw [hg, ← hgdef]
  simp only [hCDir_eq_mulOp G.hD', hCDir_eq_mulOp G.hD, Pi.sub_apply]
  rw [hΔ2]
  simp only [mulOp]
  rw [hΔ1, hmulp z hzX]

end WGrid

namespace WGrid

open WalkLocal WalkFamilies WalkBridge CompressedInverse RetainedUnit

variable (G : WGrid)

/-- **The sites of `□̃⁰` of a cube with `CubeOK` have scales at most one above its level.** -/
lemma sc_enl0_le {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ enl q 0) :
    G.T.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 :=
  sc_le_of_ballC G.hD G.hme G.heM hq.1 (G.hjT hq) (enl_zero_subset_ballC G.hme G.heM q (G.hjT hq) hz)

/-- `L^{m_w+j} + 1 ≤ R_d(j)`: the ball of `G'_□` contains `□̃⁰`, `j` the level of `□`. -/
lemma P_le_Rd {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 1 ≤ (G.Rd q.1 : ℤ) := by
  have hqn := hq.2.2.1
  have h := G.hRd q (G.hjT hq) hqn
  have he := eta_pos (k := G.S.k) G.S.Lpos
  have hsp : ∀ l, 0 ≤ sp G.S.L G.S.k l := fun l => (sp_pos (k := G.S.k) G.S.Lpos l).le
  have hs := Finset.sum_nonneg (fun l (_ : l ∈ Finset.Ico 0 (q.1 : ℕ)) => hsp l)
  have hρ : ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta G.S.L G.S.k ≤
      (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0 := by
    show _ ≤ (5 + ((0 : ℕ) : ℝ)) * (((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1) +
      2 * ((G.S.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.S.L G.S.k l
    have e1 : ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta G.S.L G.S.k =
        ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1 := by
      unfold sp; push_cast; ring
    have hpos : 0 ≤ ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1 := by have := hsp q.1; positivity
    have : 0 ≤ 2 * ((G.S.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.S.L G.S.k l := by positivity
    rw [e1, Nat.cast_zero, add_zero]
    linarith
  have h2 : (((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) + 1) * eta G.S.L G.S.k ≤ (G.Rd q.1 : ℝ) * eta G.S.L G.S.k := by
    have : (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0 +
        eta G.S.L G.S.k ≤ G.Rd q.1 * eta G.S.L G.S.k := h
    nlinarith
  have h3 := le_of_mul_le_mul_right h2 he
  exact_mod_cast h3

/-- The box of the radius `R` around a site of `□̃⁰` of a cube with `CubeOK` lies in `X`, with the configurations related. -/
lemma box_near {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ enl q 0) :
    ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (G.R q.1 : ℤ)) → LatticePaths.ofs z w ∈ G.X ∧
      G.τ.CorrAt U U' (LatticePaths.ofs z w) := by
  have hPR := G.P_le_Rd hq
  obtain ⟨-, -, hqn, -, -, hbig⟩ := hq
  intro w hw
  have hoz := abs_vma_enl_zero q hz
  have e : LatticePaths.ofs z w = LatticePaths.ofs (ciSite q) ((fun μ => (z μ - ciSite q μ).valMinAbs) + w) := by
    conv_lhs => rw [ofs_vma (ciSite q) z]
    rw [ofs_ofs]
  rw [e]
  refine hbig _ fun i => ?_
  rw [Pi.add_apply]
  have h1 := hoz i
  have h2 := hw i
  have h3 := G.hρB _ hqn
  have hP : ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl
  rw [hP] at h1
  exact (abs_add_le _ _).trans (by omega)

/-- The cut-off of a cube with `CubeOK` vanishes off `X`, and that of its image off `τ(X)`. -/
lemma hsuppX {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    (∀ z, hWDir _ G.hM G.hR G.hD q z ≠ 0 → z ∈ G.X) ∧
      ∀ y, hWDir _ G.hM' G.hR' G.hD' (G.cm q) y ≠ 0 → ∃ x ∈ G.X, G.τ.map x = y := by
  obtain ⟨hBX, -, hB'⟩ := G.ball_map hq (G.hjT hq)
  have hρ' : (cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq) (cubeC G.hM' G.hR' (q := G.cm q))).ρ 0 =
      (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0 := by
    have := cubeSpec_rhoI (T := G.T) (T' := G.T') G.hk G.hL rfl G.hme G.heM G.heM' (G.hjT hq) (G.hjT' hq)
      (cubeC G.hM G.hR (q := q)) (cubeC G.hM' G.hR' (q := G.cm q)) (r := 0) 0
    simpa [rhoI] using this
  refine ⟨fun z hz => hBX (enl_zero_subset_ballC G.hme G.heM q (G.hjT hq) (hWDir_ne_enl G.hD q hz)), fun y hy => ?_⟩
  have h1 := enl_zero_subset_ballC (r := 0) G.hme G.heM' (G.cm q) (G.hjT' hq) (hWDir_ne_enl G.hD' _ hy)
  have h2 : y ∈ ballC (hM := G.hM') (hR := G.hR') (G.cm q)
      ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0) := by
    show dist _ _ ≤ _
    rw [← hρ']
    exact h1
  obtain ⟨x, hx, hxy⟩ := hB' y h2
  exact ⟨x, hBX hx, hxy⟩

/-- The factor `K'(h_□)G_□h_□` of a cube of `T`. -/
def EF {N : ℕ} (U : Config N (SequenceAverages.N0 G.T)) (q : Cube G.T G.hM G.hR) :
    Module.End ℂ (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :=
  WalksG.Kp (DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U)) (hCDir (N := N) _ G.hM G.hR G.hD q) *
    cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD q)) (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q) *
    hCDir (N := N) _ G.hM G.hR G.hD q

/-- The factor `K'(h_□)G_□h_□` of a cube of `T'`. -/
def EF' {N : ℕ} (U' : Config N (SequenceAverages.N0 G.T')) (q : Cube G.T' G.hM' G.hR') :
    Module.End ℂ (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) :=
  WalksG.Kp (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U')) (hCDir (N := N) _ G.hM' G.hR' G.hD' q) *
    cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' q)) (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' q) *
    hCDir (N := N) _ G.hM' G.hR' G.hD' q

/-- The factor of `T'` reads its argument through the cut-off. -/
lemma EF'_apply {N : ℕ} (U' : Config N (SequenceAverages.N0 G.T')) (q : Cube G.T' G.hM' G.hR')
    (x : Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) :
    G.EF' U' q x = (WalksG.Kp (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U')) (hCDir (N := N) _ G.hM' G.hR' G.hD' q) *
      cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' q))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' q)) (hCDir (N := N) _ G.hM' G.hR' G.hD' q x) := rfl

/-- **The products of the factors `K'(h)Gh` along a walk, read through the cut-off of the preceding cube.** -/
theorem prodE_transport {N : ℕ} [NeZero N] (U : Config N (SequenceAverages.N0 G.T))
    (U' : Config N (SequenceAverages.N0 G.T')) :
    ∀ (l : List (Cube G.T G.hM G.hR)) (p : Cube G.T G.hM G.hR), (∀ c ∈ p :: l, G.CubeOK U U' c) →
      ∀ w : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ,
      hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm p) (((l.map G.cm).map (G.EF' U')).prod (G.τ.transportL G.X w)) =
        G.τ.transportL G.X (hCDir (N := N) _ G.hM G.hR G.hD p ((l.map (G.EF U)).prod w))
  | [], p, hok, w => by
    have hp := hok p List.mem_cons_self
    obtain ⟨hs, hs'⟩ := G.hsuppX hp
    rw [List.map_nil, List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, one_apply_eq_self,
      one_apply_eq_self, hCDir_eq_mulOp G.hD', hCDir_eq_mulOp G.hD]
    exact mul_transport G.τ _ _ (fun z hz => ⟨hs z hz, hs z hz, hs z hz⟩) hs' (G.hmapH hp) w
  | c :: l, p, hok, w => by
    have hp := hok p List.mem_cons_self
    have hc := hok c (List.mem_cons_of_mem p List.mem_cons_self)
    obtain ⟨hs, hs'⟩ := G.hsuppX hp
    obtain ⟨hsc, hsc'⟩ := G.hsuppX hc
    have ih := prodE_transport U U' l c (fun c' hc' => hok c' (List.mem_cons_of_mem p hc')) w
    -- the factor of `c` reads its argument through the cut-off of `c`
    have hread : hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm c) (((l.map G.cm).map (G.EF' U')).prod
        (G.τ.transportL G.X w)) =
        hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm c) (G.τ.transportL G.X ((l.map (G.EF U)).prod w)) := by
      rw [ih, hCDir_eq_mulOp G.hD', hCDir_eq_mulOp G.hD]
      exact (mul_transport G.τ _ _ (fun z hz => ⟨hsc z hz, hsc z hz, hsc z hz⟩) hsc' (G.hmapH hc) _).symm
    have hE : G.EF' U' (G.cm c) (((l.map G.cm).map (G.EF' U')).prod (G.τ.transportL G.X w)) =
        G.EF' U' (G.cm c) (G.τ.transportL G.X ((l.map (G.EF U)).prod w)) := by
      rw [EF'_apply, EF'_apply, hread]
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_apply_eq_comp,
      mul_apply_eq_comp, hE, hCDir_eq_mulOp G.hD', hCDir_eq_mulOp G.hD]
    exact mul_transport' G.τ (hWDir _ G.hM G.hR G.hD p) (hWDir _ G.hM' G.hR' G.hD' (G.cm p))
      (fun z hz => ⟨hs z hz, hs z hz⟩) hs' (G.hmapH hp) (G.EF U c ((l.map (G.EF U)).prod w))
      (G.EF' U' (G.cm c) (G.τ.transportL G.X ((l.map (G.EF U)).prod w))) fun z hzX hz =>
        G.E_near hc hzX (Rz := G.R p.1)
          (G.hRR _ hp.2.2.1 _ (G.sc_enl0_le hp (hWDir_ne_enl G.hD p hz)))
          (by have := G.hNB _ hp.2.2.1; have := G.hρB _ hp.2.2.1
              have : (0 : ℤ) ≤ G.Rd p.1 := by positivity
              have hT : (SequenceAverages.N0 G.T : ℤ) = SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) := rfl
              omega)
          (by have := G.hNB' _ hp.2.2.1; have := G.hρB _ hp.2.2.1
              have : (0 : ℤ) ≤ G.Rd p.1 := by positivity
              have hT : (SequenceAverages.N0 G.T' : ℤ) = SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') := rfl
              omega)
          (G.box_near hp (hWDir_ne_enl G.hD p hz)) _

end WGrid

/-- A difference operator vanishes at a site where its argument vanishes on the unit box. -/
lemma diffSel_zero_of_box {S : SeqDom} (U : Config N (SequenceAverages.N0 S))
    (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (z : Site (SequenceAverages.N0 S))
    (hf : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → f (ofs z v) = 0) (𝒟 : Option (Bool × Fin 4)) :
    WalkFamilies.diffSel U 𝒟 f z = 0 := by
  have h := diffSel_agreeP (σ := 1) (U := U) (U' := U) (z := z) (z' := z) (fun v _ μ => rfl) (f := 0) (f' := f)
    (fun v hv => hf v hv) 𝒟
  have e : permSel 1 𝒟 = 𝒟 := by cases 𝒟 <;> rfl
  rw [e] at h
  rw [h, map_zero]
  rfl

namespace WGrid

open WalkLocal WalkFamilies WalkBridge CompressedInverse RetainedUnit

variable (G : WGrid)

/-- **A difference operator commutes with the transport on `X`** on the functions which vanish off `□̃⁰` of a cube
with `CubeOK`. -/
theorem diffSel_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ x, g x ≠ 0 → x ∈ enl q 0) (𝒟 : Option (Bool × Fin 4)) :
    WalkFamilies.diffSel U' (permSel G.τ.σ 𝒟) (G.τ.transportL G.X g) = G.τ.transportL G.X (WalkFamilies.diffSel U 𝒟 g) := by
  obtain ⟨-, -, hqn, -, -, hbig⟩ := hq
  have hL1 := Nat.one_le_pow (G.mw + (q.1 : ℕ)) G.S.L G.S.Lpos
  have h3 := G.hρB3 _ hqn
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T' := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast h
  have hP1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast hL1
  have hlev : ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl
  have hunit : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → (∀ i, 2 * |v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T' : ℤ) := fun v hv =>
    ⟨fun i => by have := hv i; omega, fun i => by have := hv i; omega⟩
  -- the sites within `P + 1` of the centre: the unit box lies in `X`, the configurations agree, `τ` translates
  have hnear : ∀ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 1) →
      z ∈ G.X ∧ ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → ofs z v ∈ G.X ∧
        G.τ.CorrAt U U' (ofs z v) ∧ G.τ.map (ofs z v) = ofs (G.τ.map z) (v ∘ G.τ.σ.symm) := by
    intro z hz
    have e : ∀ v : Fin 4 → ℤ, ofs z v = ofs (ciSite q) ((fun μ => (z μ - ciSite q μ).valMinAbs) + v) := fun v => by
      conv_lhs => rw [ofs_vma (ciSite q) z]
      rw [ofs_ofs]
    have hb : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → ofs z v ∈ G.X ∧
        G.τ.CorrAt U U' (ofs z v) := fun v hv => by
      rw [e v]
      refine hbig _ fun i => ?_
      rw [Pi.add_apply]
      have := hz i
      have := hv i
      exact (abs_add_le _ _).trans (by omega)
    have hzX : z ∈ G.X := by
      have := (hb 0 fun i => by simp).1
      rwa [ofs_zero] at this
    exact ⟨hzX, fun v hv => ⟨(hb v hv).1, (hb v hv).2,
      G.τ.map_ofs hzX (hb v hv).1 (hunit v hv).1 (hunit v hv).2⟩⟩
  -- the unit neighbours of the sites of `□̃⁰` are near
  have henl : ∀ x ∈ enl q 0, ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) →
      ∀ i, |((ofs x v) i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 1 := by
    intro x hx v hv
    have h1 : ∀ j, |(x j - ciSite q j).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun j => by
      have := abs_vma_enl q hx j
      rw [hlev] at this
      simpa using this
    have e : ofs x v = ofs (ciSite q) ((fun μ => (x μ - ciSite q μ).valMinAbs) + v) := by
      conv_lhs => rw [ofs_vma (ciSite q) x]
      rw [ofs_ofs]
    have hw : ∀ j, |((fun μ => (x μ - ciSite q μ).valMinAbs) + v) j| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 1 :=
      fun j => by
        rw [Pi.add_apply]
        have := h1 j
        have := hv j
        exact (abs_add_le _ _).trans (by omega)
    intro i
    rw [e, vma_ofs_sub _ _ (fun j => by have := hw j; omega) i]
    exact hw i
  -- off the images of the near sites the left side vanishes
  have hzero' : ∀ y : Site (SequenceAverages.N0 G.T'), (¬ ∃ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 1) ∧ G.τ.map z = y) →
      WalkFamilies.diffSel U' (permSel G.τ.σ 𝒟) (G.τ.transportL G.X g) y = 0 := by
    intro y hy
    refine diffSel_zero_of_box U' _ y (fun v hv => ?_) _
    by_contra hne
    have hex : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = ofs y v := by
      by_contra hn
      exact hne (G.τ.transportL_nmem g hn)
    obtain ⟨x, ⟨hxX, -⟩, hxy⟩ := hex
    have hgx : g x ≠ 0 := by
      rw [← G.τ.transportL_map_mem g hxX hxX, hxy]
      exact hne
    have hx := hg x hgx
    have hv' : ∀ i, |(-(v ∘ G.τ.σ)) i| ≤ 1 := fun i => by rw [Pi.neg_apply, abs_neg]; exact hv _
    have hvv : (-(v ∘ G.τ.σ)) ∘ G.τ.σ.symm = -v := by
      funext i
      exact congrArg (fun j => -v j) (G.τ.σ.apply_symm_apply i)
    have hxn : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 1 := fun i => by
      have := henl x hx 0 (fun i => by simp) i
      rwa [ofs_zero] at this
    refine hy ⟨ofs x (-(v ∘ G.τ.σ)), henl x hx _ hv', ?_⟩
    rw [((hnear x hxn).2 _ hv').2.2, hvv, hxy, ofs_ofs, add_neg_cancel, ofs_zero]
  funext y
  by_cases hy : ∃ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 1) ∧ G.τ.map z = y
  · obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨hzX, hb⟩ := hnear z hz
    rw [G.τ.transportL_map_mem _ hzX hzX]
    refine diffSel_agreeP (fun v hv μ => ?_) (fun v hv => ?_) 𝒟
    · have hv1 : ∀ i, |v i| ≤ 1 := fun i => by simpa using hv i
      rw [← (hb v hv1).2.2]
      exact (hb v hv1).2.1.1 μ
    · rw [← (hb v hv).2.2]
      exact G.τ.transportL_map_mem g (hb v hv).1 (hb v hv).1
  · rw [hzero' y hy]
    by_cases hy' : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
    · obtain ⟨z, ⟨hzX, -⟩, rfl⟩ := hy'
      rw [G.τ.transportL_map_mem _ hzX hzX]
      refine (diffSel_zero_of_box U g z (fun v hv => ?_) 𝒟).symm
      by_contra hne
      refine hy ⟨z, fun i => ?_, rfl⟩
      have h1 := henl _ (hg _ hne) (-v) (fun i => by rw [Pi.neg_apply, abs_neg]; exact hv i) i
      rwa [ofs_ofs, add_neg_cancel, ofs_zero] at h1
    · rw [G.τ.transportL_nmem _ hy']

end WGrid

namespace WGrid

open WalkLocal WalkFamilies WalkBridge CompressedInverse RetainedUnit

variable (G : WGrid)

/-- **The terms `fac·𝒟G'_ω` of the walks under a grid map**: for a walk whose cubes have `CubeOK`, the transport on
`X` carries the term of the walk to that of the image walk. -/
theorem supD_term [NeZero N] (U : Config N (SequenceAverages.N0 G.T)) (U' : Config N (SequenceAverages.N0 G.T'))
    (𝒟 : Option (Bool × Fin 4)) (q : Cube G.T G.hM G.hR) (l : List (Cube G.T G.hM G.hR))
    (hc : ∀ c ∈ q :: l, G.CubeOK U U' c) (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (supFac G.T' (permSel G.τ.σ 𝒟) • (diffSel U' (permSel G.τ.σ 𝒟) * WalksG.walkTerm (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U'))
        (hCDir (N := N) _ G.hM' G.hR' G.hD') (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
          (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' r)) (G.cm q) (l.map G.cm))) (G.τ.transportL G.X v) =
      G.τ.transportL G.X ((supFac G.T 𝒟 • (diffSel U 𝒟 * WalksG.walkTerm (DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U))
        (hCDir (N := N) _ G.hM G.hR G.hD) (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
          (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U r)) q l)) v) := by
  have hq := hc q List.mem_cons_self
  have hsf : supFac G.T' (permSel G.τ.σ 𝒟) = supFac G.T 𝒟 := by
    have he : eta G.T'.L G.T'.k = eta G.T.L G.T.k := by
      show eta G.S'.L G.S'.k = eta G.S.L G.S.k
      rw [G.hL, G.hk]
    unfold supFac SequenceAverages.a0 permSel
    rw [he]
    cases 𝒟 <;> rfl
  -- the walk terms, with the factors after the first cube as products of `EF`
  have e1 : WalksG.walkTerm (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U')) (hCDir (N := N) _ G.hM' G.hR' G.hD')
      (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' r)) (G.cm q) (l.map G.cm) (G.τ.transportL G.X v) =
      hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) (cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q)) (hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q)
          (((l.map G.cm).map (G.EF' U')).prod (G.τ.transportL G.X v)))) := rfl
  have e2 : WalksG.walkTerm (DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U)) (hCDir (N := N) _ G.hM G.hR G.hD)
      (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
        (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U r)) q l v =
      hCDir (N := N) _ G.hM G.hR G.hD q (cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD q))
        (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q) (hCDir (N := N) _ G.hM G.hR G.hD q
          ((l.map (G.EF U)).prod v))) := rfl
  have hw : WalksG.walkTerm (DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U')) (hCDir (N := N) _ G.hM' G.hR' G.hD')
      (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
        (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' r)) (G.cm q) (l.map G.cm) (G.τ.transportL G.X v) =
      G.τ.transportL G.X (WalksG.walkTerm (DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U)) (hCDir (N := N) _ G.hM G.hR G.hD)
        (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
          (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U r)) q l v) := by
    obtain ⟨hs, hs'⟩ := G.hsuppX hq
    have hh : hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.transportL G.X ((l.map (G.EF U)).prod v)) =
        G.τ.transportL G.X (hCDir (N := N) _ G.hM G.hR G.hD q ((l.map (G.EF U)).prod v)) := by
      rw [hCDir_eq_mulOp G.hD', hCDir_eq_mulOp G.hD]
      exact mul_transport G.τ _ _ (fun z hz => ⟨hs z hz, hs z hz, hs z hz⟩) hs' (G.hmapH hq) _
    rw [e1, e2, G.prodE_transport U U' l q hc v, ← hh]
    exact G.F hq _
  -- the term of the walk vanishes off `□̃⁰` of the first cube
  have hsupp : ∀ x, WalksG.walkTerm (DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U)) (hCDir (N := N) _ G.hM G.hR G.hD)
      (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
        (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U r)) q l v x ≠ 0 → x ∈ enl q 0 := fun x hx => by
    refine hWDir_ne_enl G.hD q fun h0 => hx ?_
    rw [e2, hCDir_eq_mulOp G.hD]
    show ((hWDir _ G.hM G.hR G.hD q x : ℝ) : ℂ) • _ = 0
    rw [h0, Complex.ofReal_zero, zero_smul]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, hsf, map_smul, hw,
    G.diffSel_transport hq _ hsupp 𝒟]

end WGrid

/-- A scalar walk and its reversal have the same region. -/
lemma walkX_eq_rev {S0 : SeqDom} {hM0 : 12 ≤ S0.L ^ S0.mM} {hR0 : 12 * S0.L ≤ S0.R}
    {ΩD : Set (Tor (ellT S0.L S0.mT))} {hD0 : GridDirichlet S0 hM0 hR0 ΩD} {RW : ℕ}
    (hw : SFBounds.WideDom S0 (S0.ef ⁻¹' ΩD)) (q : Cube S0 hM0 hR0) (l : List (Cube S0 hM0 hR0)) (hq) (hc) :
    (scalarWalk hD0 RW hw q l hq hc).X = (scalarWalkRev hD0 RW hw q l hq hc).X := by
  unfold RWalk.X
  show (⋃ c ∈ (q :: l).map (fun c => (c, 0)), enl c.1 (c.2 + 9)) =
    ⋃ c ∈ ((q :: l).map (fun c => (c, 0))).reverse, enl c.1 (c.2 + 9)
  simp only [List.mem_reverse]

namespace WGrid

open scoped Matrix.Norms.L2Operator

variable (G : WGrid)

/-- The walks of the indices. -/
abbrev ωD (RW : ℕ) (j : G.Ix) : RWalk G.hD RW := scalarWalk G.hD RW G.wideDom j.1.1 j.1.2 j.2.1 j.2.2

/-- The walks of the second indices. -/
abbrev ωD' (RW : ℕ) (j : G.Ix') : RWalk G.hD' RW :=
  scalarWalk G.hD' RW G.wideDom' j.1.1 j.1.2 j.2.1 j.2.2

/-- **The bijection of the indices whose walks lie in the regions**, for the walks in their order. -/
def eIxD (RW : ℕ) : {ι : G.Ix // (G.ωD RW ι).X ⊆ G.X} ≃ {ι' : G.Ix' // (G.ωD' RW ι').X ⊆ G.τ.map '' G.X} :=
  ((Equiv.subtypeEquivRight fun ι => by rw [walkX_eq_rev]).trans (G.eIx RW)).trans
    (Equiv.subtypeEquivRight fun ι' => by rw [walkX_eq_rev])

/-- **`eq:walk-locality` for the family `fac·𝒟G'_ω`** (`family_sup_D`): the transport on `X` carries the term of a
scalar walk whose region lies in `X` to the term of the image walk, at quadruples related by `τ` on the region; the
index bijection is `eIxD`. -/
theorem famTransport_supD {N : ℕ} [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW : ℕ) (𝒟 : Option (Bool × Fin 4)) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ωD RW)
      (fun j Φ => LinearMap.toContinuousLinearMap (supFac G.T 𝒟 • (diffSel Φ.U 𝒟 *
        WalksG.walkTerm (DeltaS G.T.toDomSeq Φ.U (SFBounds.Wf G.T Φ.U)) (hCDir (N := N) _ G.hM G.hR G.hD)
          (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
            (scalarCubeOp G.hM G.hR G.hme G.heM G.hD Φ.U r)) j.1.1 j.1.2)))
      (G.ωD' RW)
      (fun j Φ => LinearMap.toContinuousLinearMap (supFac G.T' (permSel G.τ.σ 𝒟) • (diffSel Φ.U (permSel G.τ.σ 𝒟) *
        WalksG.walkTerm (DeltaS G.T'.toDomSeq Φ.U (SFBounds.Wf G.T' Φ.U)) (hCDir (N := N) _ G.hM' G.hR' G.hD')
          (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
            (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' Φ.U r)) j.1.1 j.1.2))) := by
  refine ⟨G.eIxD RW, fun ι => ⟨?_, fun Φ Φ' _ hEq f => ?_⟩⟩
  · -- the image walk
    show (G.cm ι.1.1.1 :: ι.1.1.2.map G.cm).map (fun c => (c, 0)) =
      ((ι.1.1.1 :: ι.1.1.2).map fun c => (c, 0)).map fun c => (G.cm c.1, c.2)
    simp only [List.map_map, List.map_cons, Function.comp_def]
  · -- the terms
    have hL1 := Nat.one_le_pow (G.mw + G.n) G.S.L G.S.Lpos
    have hN3 : 3 ≤ SequenceAverages.N0 G.T := by
      have := G.hsm40
      show 3 ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
      omega
    have hN3' : 3 ≤ SequenceAverages.N0 G.T' := by
      have := G.hsm40'
      show 3 ≤ SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC')
      omega
    have hX : (G.ω RW ι.1).X ⊆ G.X := by
      rw [← walkX_eq_rev]
      exact ι.2
    have hgood := G.goods ⟨ι.1, hX⟩
    -- the region of the walk and the configurations on it
    have hωX : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, enl c 9 ⊆ (G.ωD RW ι.1).X :=
      (walkX_sub_iff (RW := RW) G.wideDom _ _ ι.1.2.1 ι.1.2.2 _).1 (walkX_eq_rev _ _ _ _ _).symm.subset
    have hU : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, ∀ z ∈ enl c 9, ∀ μ, z + CoreLean.unit _ μ ∈ enl c 9 →
        Φ'.U (G.τ.σ μ) (G.τ.map z) = Φ.U μ z := fun c hc z hz μ hzμ => by
      have hz1 := hωX c hc hz
      have hz2 := hωX c hc hzμ
      have hzX := ι.2 hz1
      have hzX' := ι.2 hz2
      have h1 := hEq.1.2.1 (G.τ.σ μ) (G.τ.map z) ⟨z, hz1, rfl⟩
        (by rw [← G.τ.map_add_unit hN3 hN3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
      rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
    have hok : ∀ c ∈ ι.1.1.1 :: ι.1.1.2, G.CubeOK Φ.U Φ'.U c := fun c hc =>
      G.cubeOK_of_region Φ.U Φ'.U c (hgood c hc).1 (hgood c hc).2 (hU c hc)
        (hEq.2.imp id fun hg z hz => hg z (hωX c hc hz))
    show (supFac G.T' (permSel G.τ.σ 𝒟) • (diffSel Φ'.U (permSel G.τ.σ 𝒟) *
        WalksG.walkTerm (DeltaS G.T'.toDomSeq Φ'.U (SFBounds.Wf G.T' Φ'.U)) (hCDir (N := N) _ G.hM' G.hR' G.hD')
          (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
            (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' Φ'.U r)) (G.cm ι.1.1.1) (ι.1.1.2.map G.cm)))
          (G.τ.transportL G.X f) =
      G.τ.transportL G.X ((supFac G.T 𝒟 • (diffSel Φ.U 𝒟 *
        WalksG.walkTerm (DeltaS G.T.toDomSeq Φ.U (SFBounds.Wf G.T Φ.U)) (hCDir (N := N) _ G.hM G.hR G.hD)
          (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
            (scalarCubeOp G.hM G.hR G.hme G.heM G.hD Φ.U r)) ι.1.1.1 ι.1.1.2)) f)
    exact G.supD_term Φ.U Φ'.U 𝒟 ι.1.1.1 ι.1.1.2 hok f

end WGrid

end GridMaps
end CoreLean
