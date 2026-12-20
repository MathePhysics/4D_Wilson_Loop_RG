import CoreLean.GridBIW2

/-! # The error terms of `lem:block-inverse-walks` under grid maps

The error terms of the parametrix of the block inverse are indexed by `(ι, □, kind)`: an index of the shifted family
`𝒜 = (𝒴_ι) ∪ (𝒵_□)`, a cube `□` of `𝒟` whose cube `□̃^{R_X+4}` meets the last enlarged cube of the walk of `ι`, and a
kind, with `ι ∉ I_□` for the kind `true`; the walk is that of `ι` followed by `(□, R_X)`, and the term is
`−h̄_□1_{S_□}𝒜_ι1_{S_□}Γ_□h̄_□` or `−[𝒜_ι, h̄_□]Γ_□h̄_□` (`biErrK`). The grid map carries the indices with walks in `X`
onto those with walks in `τ(X)`, the meeting of the cubes and the condition `ι ∉ I_□` being preserved, and the terms
correspond (`famTransport_biErr`).
* `walkImage_last`, `err_intertwine`, `biErrK`, `WGrid.famTransport_biErr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ} [NeZero N]

/-- **The error terms of the parametrix intertwine** when their factors do. -/
lemma err_intertwine {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V']
    [NormedSpace ℂ V'] (J : V →ₗ[ℂ] V') (b : Bool) {Hb Rs A Gm : V →L[ℂ] V} {Hb' Rs' A' Gm' : V' →L[ℂ] V'}
    (hH : ∀ v, Hb' (J v) = J (Hb v)) (hR : ∀ v, Rs' (J v) = J (Rs v)) (hA : ∀ v, A' (J v) = J (A v))
    (hG : ∀ v, Gm' (J v) = J (Gm v)) (v : V) :
    (if b then -(Hb'.comp (Rs'.comp (A'.comp (Rs'.comp (Gm'.comp Hb'))))) else
        -(((A'.comp Hb') - Hb'.comp A').comp (Gm'.comp Hb'))) (J v) =
      J ((if b then -(Hb.comp (Rs.comp (A.comp (Rs.comp (Gm.comp Hb))))) else
        -(((A.comp Hb) - Hb.comp A).comp (Gm.comp Hb))) v) := by
  cases b
  · simp only [Bool.false_eq_true, if_false, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, hH, hG, hA, map_neg, map_sub]
  · simp only [if_true, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, hH, hG, hR, hA, map_neg]

section Walks

variable {S S' : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {hM' : 12 ≤ S'.L ^ S'.mM}
  {hR' : 12 * S'.L ≤ S'.R} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} {ΩD : Set (Tor (ellT S.L S.mT))}
  {ΩD' : Set (Tor (ellT S'.L S'.mT))} {hD : GridDirichlet S hM hR ΩD} {hD' : GridDirichlet S' hM' hR' ΩD'} {RW : ℕ}

/-- The last cube of the image walk is the image of the last cube. -/
lemma walkImage_last {τ : GridMap S S' n X} {hk : S'.k = S.k} {ω : RWalk hD RW} {ω' : RWalk hD' RW}
    (h : WalkImage (hM' := hM') (hR' := hR') τ hk ω ω') :
    ω'.last = (τ.cubeMap (hM' := hM') (hR' := hR') hk ω.last.1, ω.last.2) := by
  unfold RWalk.last
  have e : ω'.cubes = ω.cubes.map fun c => (τ.cubeMap (hM' := hM') (hR' := hR') hk c.1, c.2) := h
  simp only [e, List.getLast_map]

end Walks

/-- **The error terms of the parametrix of `(Y + 𝒵)^{-1}`** (`biPK`). -/
abbrev biErrK {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {GG : GaugeGroup N} (hG : GG.LieInput)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {RW RX : ℕ} (hRXW : RX ≤ RW)
    (γb : ℝ) {I : Type} (KY : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ)) (ωY : I → RWalk hD RW) :
    ErrIdx (Awalk hD RW ωY) (Isq hD RW ωY) RX → Quad S N →
      (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  fun k Φ => if k.1.2.2 then -((biHop hD k.1.2.1.1).comp ((restrBonds (biSsq hD k.1.2.1.1)).comp
      ((Aterm hD hG γb KY k.1.1 Φ).comp ((restrBonds (biSsq hD k.1.2.1.1)).comp
        ((biGam hG hD RW γb KY ωY k.1.2.1.1 Φ).comp (biHop hD k.1.2.1.1))))))
    else -(((Aterm hD hG γb KY k.1.1 Φ).comp (biHop hD k.1.2.1.1) -
      (biHop hD k.1.2.1.1).comp (Aterm hD hG γb KY k.1.1 Φ)).comp
        ((biGam hG hD RW γb KY ωY k.1.2.1.1 Φ).comp (biHop hD k.1.2.1.1)))

namespace WGrid

variable (G : WGrid)

variable {GG : GaugeGroup N} (hG : GG.LieInput) {RW RX : ℕ} (hRXW : RX ≤ RW) (m : ℝ) {I I' : Type}
  {ωY : I → RWalk G.hD RW} {ωY' : I' → RWalk G.hD' RW}
  {KY : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
  {KY' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
  {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}

/-- The region of an error walk: the region of the walk of `ι` and the cube `□̃^{R_X+9}`. -/
lemma biErrW_X (k : ErrIdx (Awalk G.hD RW ωY) (Isq G.hD RW ωY) RX) :
    (biErrW G.hD hRXW ωY k).X = (Awalk G.hD RW ωY k.1.1).X ∪ enl k.1.2.1.1 (RX + 9) := by
  rw [RWalk.X_of_append (a := Awalk G.hD RW ωY k.1.1) (b := biW1 G.hD RW RX hRXW k.1.2.1) rfl]
  congr 1
  exact G.ω1r_X RW RX hRXW k.1.2.1

lemma biErrW_X' (k : ErrIdx (Awalk G.hD' RW ωY') (Isq G.hD' RW ωY') RX) :
    (biErrW G.hD' hRXW ωY' k).X = (Awalk G.hD' RW ωY' k.1.1).X ∪ enl k.1.2.1.1 (RX + 9) := by
  rw [RWalk.X_of_append (a := Awalk G.hD' RW ωY' k.1.1) (b := biW1 G.hD' RW RX hRXW k.1.2.1) rfl]
  congr 1
  exact G.ω1r'_X RW RX hRXW k.1.2.1

/-- The meeting of `□̃^{R_X+4}` with the last enlarged cube of a walk is carried by the grid map. -/
lemma inter_fw {ω : RWalk G.hD RW} {ω' : RWalk G.hD' RW} (h : WalkImage G.τ G.hk ω ω') (hX : ω.X ⊆ G.X)
    {sq : Cube G.T G.hM G.hR} (hsq : G.Good sq) (hsqX : enl sq (RX + 9) ⊆ G.X)
    (hint : (enl sq (RX + 4) ∩ enl ω.last.1 (ω.last.2 + 4)).Nonempty) :
    (enl (G.cm sq) (RX + 4) ∩ enl ω'.last.1 (ω'.last.2 + 4)).Nonempty := by
  obtain ⟨x, hx1, hx2⟩ := hint
  have hxX : x ∈ G.X := hsqX (enl_mono sq (by omega) hx1)
  have hlast : ω.last ∈ ω.cubes := List.getLast_mem ω.ne
  have hlX : enl ω.last.1 (ω.last.2 + 9) ⊆ G.X := fun z hz => hX (Set.mem_iUnion₂.2 ⟨_, hlast, hz⟩)
  have hlg : G.Good ω.last.1 := ⟨(ω.mem _ hlast).1, (enl_mono _ (by omega)).trans hlX⟩
  have hlev := G.good_level hsq
  have hlev' := G.good_level hlg
  rw [walkImage_last h]
  exact ⟨G.τ.map x,
    (G.τ.mem_enl_map G.hk G.hL rfl sq (by omega) (hsq.2 (refSite_mem_enl sq 9)) (hsq.2 (ciSite_mem_enl sq 9))
      (RX + 4) hxX).1 hx1,
    (G.τ.mem_enl_map G.hk G.hL rfl ω.last.1 (by omega) (hlg.2 (refSite_mem_enl _ 9)) (hlg.2 (ciSite_mem_enl _ 9))
      (ω.last.2 + 4) hxX).1 hx2⟩

/-- The converse: the meeting on the image side comes from a meeting in `X`. -/
lemma inter_bw {ω : RWalk G.hD RW} {ω' : RWalk G.hD' RW} (h : WalkImage G.τ G.hk ω ω') (hX : ω.X ⊆ G.X)
    {sq : Cube G.T G.hM G.hR} (hsq : G.Good sq) (hsqX : enl (G.cm sq) (RX + 9) ⊆ G.τ.map '' G.X)
    (hint : (enl (G.cm sq) (RX + 4) ∩ enl ω'.last.1 (ω'.last.2 + 4)).Nonempty) :
    (enl sq (RX + 4) ∩ enl ω.last.1 (ω.last.2 + 4)).Nonempty := by
  obtain ⟨y, hy1, hy2⟩ := hint
  obtain ⟨x, hxX, rfl⟩ := hsqX (enl_mono _ (by omega) hy1)
  have hlast : ω.last ∈ ω.cubes := List.getLast_mem ω.ne
  have hlX : enl ω.last.1 (ω.last.2 + 9) ⊆ G.X := fun z hz => hX (Set.mem_iUnion₂.2 ⟨_, hlast, hz⟩)
  have hlg : G.Good ω.last.1 := ⟨(ω.mem _ hlast).1, (enl_mono _ (by omega)).trans hlX⟩
  have hlev := G.good_level hsq
  have hlev' := G.good_level hlg
  rw [walkImage_last h] at hy2
  exact ⟨x,
    (G.τ.mem_enl_map G.hk G.hL rfl sq (by omega) (hsq.2 (refSite_mem_enl sq 9)) (hsq.2 (ciSite_mem_enl sq 9))
      (RX + 4) hxX).2 hy1,
    (G.τ.mem_enl_map G.hk G.hL rfl ω.last.1 (by omega) (hlg.2 (refSite_mem_enl _ 9)) (hlg.2 (ciSite_mem_enl _ 9))
      (ω.last.2 + 4) hxX).2 hy2⟩

/-- **`eq:walk-locality` for the error terms of the parametrix of `(Y + 𝒵)^{-1}`**, from the transport of the shifted
family `𝒜`, at quadruples at which the series `Σ_{I_□}𝒜_ι` converge in both settings, for `32L ≤ R_X ≤ R_W` and
`2(R_W + 10)P` below the sides of the tori. -/
theorem famTransport_biErr (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hA : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Awalk G.hD RW ωY) (Aterm G.hD hG m KY) (Awalk G.hD' RW ωY') (Aterm G.hD' hG m KY'))
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW ωY q => Aterm G.hD hG m KY ι.1 Φ)
    (hs' : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW ωY' (G.cm q) => Aterm G.hD' hG m KY' ι'.1 Φ') :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (biErrW G.hD hRXW ωY)
      (biErrK hG G.hD hRXW m KY ωY) (biErrW G.hD' hRXW ωY') (biErrK hG G.hD' hRXW m KY' ωY') := by
  have hAc := hA
  obtain ⟨e, he⟩ := hA
  have hL : 32 * G.T'.L = 32 * G.T.L := by show 32 * G.S'.L = 32 * G.S.L; rw [G.hL]
  have hsmR : 2 * (RX + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T :=
    (Nat.mul_le_mul_right _ (by omega)).trans hsm
  have hsmR' : 2 * ((RX + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T' :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) hsm'
  -- the forward data
  have fd : ∀ k : {k : ErrIdx (Awalk G.hD RW ωY) (Isq G.hD RW ωY) RX // (biErrW G.hD hRXW ωY k).X ⊆ G.X},
      (Awalk G.hD RW ωY k.1.1.1).X ⊆ G.X ∧ enl k.1.1.2.1.1 (RX + 9) ⊆ G.X := fun k => by
    have := k.2
    rw [G.biErrW_X hRXW] at this
    exact ⟨Set.subset_union_left.trans this, Set.subset_union_right.trans this⟩
  have fg : ∀ k : {k : ErrIdx (Awalk G.hD RW ωY) (Isq G.hD RW ωY) RX // (biErrW G.hD hRXW ωY k).X ⊆ G.X},
      G.Good k.1.1.2.1.1 := fun k => ⟨k.1.1.2.1.2, (enl_mono _ (by omega)).trans (fd k).2⟩
  -- the backward data
  have bd : ∀ k' : {k : ErrIdx (Awalk G.hD' RW ωY') (Isq G.hD' RW ωY') RX //
      (biErrW G.hD' hRXW ωY' k).X ⊆ G.τ.map '' G.X},
      (Awalk G.hD' RW ωY' k'.1.1.1).X ⊆ G.τ.map '' G.X ∧ enl k'.1.1.2.1.1 (RX + 9) ⊆ G.τ.map '' G.X := fun k' => by
    have := k'.2
    rw [G.biErrW_X' hRXW] at this
    exact ⟨Set.subset_union_left.trans this, Set.subset_union_right.trans this⟩
  have bg : ∀ k' : {k : ErrIdx (Awalk G.hD' RW ωY') (Isq G.hD' RW ωY') RX //
      (biErrW G.hD' hRXW ωY' k).X ⊆ G.τ.map '' G.X}, G.Good' k'.1.1.2.1.1 := fun k' =>
    ⟨k'.1.1.2.1.2, (enl_mono _ (by omega)).trans (bd k').2⟩
  have bsq : ∀ k' : {k : ErrIdx (Awalk G.hD' RW ωY') (Isq G.hD' RW ωY') RX //
      (biErrW G.hD' hRXW ωY' k).X ⊆ G.τ.map '' G.X}, enl (G.preC k'.1.1.2.1.1) (RX + 9) ⊆ G.X := fun k' =>
    G.enl_pre_big (G.preC_spec (bg k')).2 hsmR' (by rw [(G.preC_spec (bg k')).1]; exact (bd k').2)
  have himg : ∀ ι' : {ι' // (Awalk G.hD' RW ωY' ι').X ⊆ G.τ.map '' G.X},
      WalkImage G.τ G.hk (Awalk G.hD RW ωY (e.symm ι').1) (Awalk G.hD' RW ωY' ι'.1) := fun ι' => by
    have := (he (e.symm ι')).1
    rwa [e.apply_symm_apply] at this
  let fw : {k : ErrIdx (Awalk G.hD RW ωY) (Isq G.hD RW ωY) RX // (biErrW G.hD hRXW ωY k).X ⊆ G.X} →
      {k : ErrIdx (Awalk G.hD' RW ωY') (Isq G.hD' RW ωY') RX // (biErrW G.hD' hRXW ωY' k).X ⊆ G.τ.map '' G.X} :=
    fun k => ⟨⟨((e ⟨k.1.1.1, (fd k).1⟩).1, ⟨G.cm k.1.1.2.1.1, (G.cm_good (fg k)).1⟩, k.1.1.2.2),
      G.inter_fw (he ⟨k.1.1.1, (fd k).1⟩).1 (fd k).1 (fg k) (fd k).2 k.1.2.1, fun hb hmem => k.1.2.2 hb (by
        show (Awalk G.hD RW ωY k.1.1.1).X ⊆ enl k.1.1.2.1.1 (32 * G.T.L)
        rw [← G.walkImage_sub_enl (he ⟨k.1.1.1, (fd k).1⟩).1 (fd k).1 hsm (fg k), ← hL]
        exact hmem)⟩, by
      rw [G.biErrW_X' hRXW]
      exact Set.union_subset (e ⟨k.1.1.1, (fd k).1⟩).2 (G.enl_img_big (fg k) hsmR (fd k).2)⟩
  let bw : {k : ErrIdx (Awalk G.hD' RW ωY') (Isq G.hD' RW ωY') RX //
      (biErrW G.hD' hRXW ωY' k).X ⊆ G.τ.map '' G.X} →
      {k : ErrIdx (Awalk G.hD RW ωY) (Isq G.hD RW ωY) RX // (biErrW G.hD hRXW ωY k).X ⊆ G.X} :=
    fun k' => ⟨⟨((e.symm ⟨k'.1.1.1, (bd k').1⟩).1, ⟨G.preC k'.1.1.2.1.1, (G.preC_spec (bg k')).2.1⟩, k'.1.1.2.2),
      G.inter_bw (himg ⟨k'.1.1.1, (bd k').1⟩) (e.symm ⟨k'.1.1.1, (bd k').1⟩).2 (G.preC_spec (bg k')).2
        (by rw [(G.preC_spec (bg k')).1]; exact (bd k').2) (by rw [(G.preC_spec (bg k')).1]; exact k'.1.2.1),
      fun hb hmem => k'.1.2.2 hb (by
        show (Awalk G.hD' RW ωY' k'.1.1.1).X ⊆ enl k'.1.1.2.1.1 (32 * G.T'.L)
        rw [hL, ← (G.preC_spec (bg k')).1, G.walkImage_sub_enl (himg ⟨k'.1.1.1, (bd k').1⟩)
          (e.symm ⟨k'.1.1.1, (bd k').1⟩).2 hsm (G.preC_spec (bg k')).2]
        exact hmem)⟩, by
      rw [G.biErrW_X hRXW]
      exact Set.union_subset (e.symm ⟨k'.1.1.1, (bd k').1⟩).2 (bsq k')⟩
  refine ⟨{ toFun := fw, invFun := bw, left_inv := fun k => ?_, right_inv := fun k' => ?_ }, fun k => ⟨?_, ?_⟩⟩
  · apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext (Subtype.ext (G.preC_cm (fg k))) rfl)
    show (e.symm ⟨(e ⟨k.1.1.1, (fd k).1⟩).1, _⟩).1 = k.1.1.1
    rw [Subtype.coe_eta, e.symm_apply_apply]
  · apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext (Subtype.ext (G.preC_spec (bg k')).1) rfl)
    show (e ⟨(e.symm ⟨k'.1.1.1, (bd k').1⟩).1, _⟩).1 = k'.1.1.1
    rw [Subtype.coe_eta, e.apply_symm_apply]
  · -- the image walk
    show (Awalk G.hD' RW ωY' (e ⟨k.1.1.1, (fd k).1⟩).1).cubes ++ [(G.cm k.1.1.2.1.1, RX)] =
      ((Awalk G.hD RW ωY k.1.1.1).cubes ++ [(k.1.1.2.1.1, RX)]).map fun c => (G.cm c.1, c.2)
    rw [List.map_append, (he ⟨k.1.1.1, (fd k).1⟩).1]
    rfl
  · -- the terms
    intro Φ Φ' hΦ hE f
    have hsq := fg k
    have hsqX := (fd k).2
    have hregX : (biErrW G.hD hRXW ωY k.1).X = (Awalk G.hD RW ωY k.1.1.1).X ∪ enl k.1.1.2.1.1 (RX + 9) :=
      G.biErrW_X hRXW k.1
    have hsub1 : (Awalk G.hD RW ωY k.1.1.1).X ⊆ (biErrW G.hD hRXW ωY k.1).X := by
      rw [hregX]; exact Set.subset_union_left
    have hsub2 : enl k.1.1.2.1.1 (RX + 9) ⊆ (biErrW G.hD hRXW ωY k.1).X := by
      rw [hregX]; exact Set.subset_union_right
    have h32 : enl k.1.1.2.1.1 (32 * G.T.L) ⊆ enl k.1.1.2.1.1 (RX + 9) := enl_mono _ (by omega)
    have hE32 : Φ'.EqOn (G.τ.transportQuad (enl k.1.1.2.1.1 (32 * G.T.L)) Φ)
        (G.τ.map '' enl k.1.1.2.1.1 (32 * G.T.L)) :=
      Quad.EqOn.trans' (hE.mono (Set.image_mono (h32.trans hsub2)))
        (G.τ.transportQuad_eqOn (h32.trans hsub2) (h32.trans hsqX) Φ)
    have hΦ32 := admissible_mono hΦ (h32.trans hsub2)
    -- `CubeOK` at the cube of the index
    have hok : G.CubeOK Φ.U Φ'.U k.1.1.2.1.1 := by
      have hωX : enl k.1.1.2.1.1 9 ⊆ (biErrW G.hD hRXW ωY k.1).X := (enl_mono _ (by omega)).trans hsub2
      refine G.cubeOK_of_region Φ.U Φ'.U k.1.1.2.1.1 hsq.1 hsq.2 fun z hz μ hzμ => ?_
      have hz1 := hωX hz
      have hz2 := hωX hzμ
      have hzX := k.2 hz1
      have hzX' := k.2 hz2
      have h1 := hE.2.1 μ (G.τ.map z) ⟨z, hz1, rfl⟩
        (by rw [← G.τ.map_add_unit G.N3 G.N3' μ hzX hzX']; exact ⟨_, hz2, rfl⟩)
      rw [h1.1, (G.τ.transportQuad_map Φ hz1 hzX).1 μ]
    have hsq' : enl (G.cm k.1.1.2.1.1) (32 * G.T.L) ⊆ G.τ.map '' G.X :=
      (enl_mono _ (by omega)).trans (G.enl_img_big hsq hsmR hsqX)
    have hΓ : ∀ v, Γsh G.hD' RW hG m KY' ωY' (G.cm k.1.1.2.1.1) Φ' (G.transportD v) =
        G.transportD (Γsh G.hD RW hG m KY ωY k.1.1.2.1.1 Φ v) := fun v =>
      G.Γsh_transport hG m hsm hAc hok hsq (h32.trans hsqX) hsq' hΦ32 hE32 (hs _ Φ hsq hΦ32)
        (hs' _ Φ Φ' hsq (h32.trans hsqX) hΦ32 hE32) v
    have hAι : ∀ v, Aterm G.hD' hG m KY' (e ⟨k.1.1.1, (fd k).1⟩).1 Φ' (G.transportD v) =
        G.transportD (Aterm G.hD hG m KY k.1.1.1 Φ v) := fun v =>
      (he ⟨k.1.1.1, (fd k).1⟩).2 Φ Φ' (admissible_mono hΦ hsub1)
        (Quad.EqOn.trans' (hE.mono (Set.image_mono hsub1)) (G.τ.transportQuad_eqOn hsub1 (fd k).1 Φ)) v
    have hgam : biGam hG G.hD' RW m KY' ωY' (G.cm k.1.1.2.1.1) Φ' = Γsh G.hD' RW hG m KY' ωY' (G.cm k.1.1.2.1.1) Φ' :=
      if_pos hok.2.1
    have hgam0 : biGam hG G.hD RW m KY ωY k.1.1.2.1.1 Φ = Γsh G.hD RW hG m KY ωY k.1.1.2.1.1 Φ := if_pos hok.1
    show (if k.1.1.2.2 then -((biHop G.hD' (G.cm k.1.1.2.1.1)).comp ((restrBonds (biSsq G.hD' (G.cm k.1.1.2.1.1))).comp
        ((Aterm G.hD' hG m KY' (e ⟨k.1.1.1, (fd k).1⟩).1 Φ').comp
          ((restrBonds (biSsq G.hD' (G.cm k.1.1.2.1.1))).comp
            ((biGam hG G.hD' RW m KY' ωY' (G.cm k.1.1.2.1.1) Φ').comp (biHop G.hD' (G.cm k.1.1.2.1.1)))))))
      else -(((Aterm G.hD' hG m KY' (e ⟨k.1.1.1, (fd k).1⟩).1 Φ').comp (biHop G.hD' (G.cm k.1.1.2.1.1)) -
        (biHop G.hD' (G.cm k.1.1.2.1.1)).comp (Aterm G.hD' hG m KY' (e ⟨k.1.1.1, (fd k).1⟩).1 Φ')).comp
          ((biGam hG G.hD' RW m KY' ωY' (G.cm k.1.1.2.1.1) Φ').comp (biHop G.hD' (G.cm k.1.1.2.1.1)))))
        (G.transportDl f) =
      G.transportDl ((if k.1.1.2.2 then -((biHop G.hD k.1.1.2.1.1).comp ((restrBonds (biSsq G.hD k.1.1.2.1.1)).comp
        ((Aterm G.hD hG m KY k.1.1.1 Φ).comp ((restrBonds (biSsq G.hD k.1.1.2.1.1)).comp
          ((biGam hG G.hD RW m KY ωY k.1.1.2.1.1 Φ).comp (biHop G.hD k.1.1.2.1.1))))))
      else -(((Aterm G.hD hG m KY k.1.1.1 Φ).comp (biHop G.hD k.1.1.2.1.1) -
        (biHop G.hD k.1.1.2.1.1).comp (Aterm G.hD hG m KY k.1.1.1 Φ)).comp
          ((biGam hG G.hD RW m KY ωY k.1.1.2.1.1 Φ).comp (biHop G.hD k.1.1.2.1.1)))) f)
    rw [hgam, hgam0]
    exact err_intertwine G.transportDl k.1.1.2.2 (fun v => G.biHop_transport hok v)
      (fun v => G.restrBiS_transport hok v) hAι hΓ f

end WGrid

end GridMaps
end CoreLean
