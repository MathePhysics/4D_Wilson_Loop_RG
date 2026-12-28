module

public import CoreLean.SA2a
public import CoreLean.GridVWFam
public import CoreLean.GridGamOf

@[expose] public section

/-! # The operators of one cube on the data under grid maps

The transport of the data on the bonds of the layers (`transportD`) is linear (`transportDl`). At a cube with `CubeOK`
it carries the restriction to the bonds `S_□` with the first end in `□̃⁰` (`restrBiS_transport`), the multiplication by
`h̄_□` (`biHop_transport`), and the complement term `𝒵_□` of `lem:block-inverse-walks` (`zop_transport`); it maps the
data on `S_□` bijectively onto those on `S_{τ□}` (`biS_surj`, `biS_inj`).
* `WGrid.transportDl`, `WGrid.mem_biSsq`, `WGrid.restrBiS_transport`, `WGrid.biHop_transport`,
  `WGrid.zop_transport`, `WGrid.biS_surj`, `WGrid.biS_inj`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid)

/-- **The transport of the data is linear.** -/
def transportDl : (LBond G.T → Mat) →ₗ[ℂ] (LBond G.T' → Mat) where
  toFun := G.transportD
  map_add' ν μ := by
    funext c'
    by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
    · obtain ⟨c, hc, rfl⟩ := h
      simp only [Pi.add_apply, G.transportD_map]
    · simp only [Pi.add_apply, G.transportD_nmem _ h, add_zero]
  map_smul' a ν := by
    funext c'
    by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
    · obtain ⟨c, hc, rfl⟩ := h
      simp only [Pi.smul_apply, G.transportD_map, RingHom.id_apply]
    · simp only [Pi.smul_apply, G.transportD_nmem _ h, smul_zero, RingHom.id_apply]

lemma transportDl_apply (ν : LBond G.T → Mat) : G.transportDl ν = G.transportD ν := rfl

/-- **A bond of the layers of `T'` with its initial site `τ(z)`, `z ∈ X`, is the image of a bond.** -/
lemma lbond_pre (c' : LBond G.T') {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ G.X)
    (he : initialFine G.T' c' = G.τ.map z) : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c' :=
  ⟨G.mkBond c' hz he, by rw [G.initialFine_mkBond]; exact hz, G.lbMap_mkBond c' hz he⟩

/-- The bonds `S_□` of a cube of `𝒟`: the retained bonds with the first end in `□̃⁰`. -/
lemma mem_biSsq {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (c : LBond S) :
    c ∈ biSsq hD q ↔ c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD ∧ initialFine S c ∈ enl q 0 := by
  classical
  unfold biSsq
  rw [if_pos hq]
  constructor
  · intro h
    exact mem_sBonds_sq0 h
  · intro h
    refine ⟨h.1, ?_⟩
    unfold sq0
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h.2⟩

omit [NeZero N] in
/-- The bonds of the layers of the positive scales are retained in a wide domain. -/
lemma retained_of_isWide {S : SeqDom} (hR : 12 * S.L ≤ S.R) {ΩD : Set (Tor (ellT S.L S.mT))} (h : S.IsWide ΩD)
    (c : LBond S) (hc : 0 < c.scale) : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD := by
  refine BlockFormDirichlet.retained_of_scale_pos S ΩD ?_ (fun x hx z hz => ?_) c hc
  · exact (by omega : 2 * S.L ≤ S.R).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  · rcases h with h | h
    · exact h ▸ Set.mem_univ _
    · exact h z ⟨x, hx, hz.trans (by have := SeqDom.sp_pos (k := S.k) S.Lpos 1; linarith)⟩

omit [NeZero N] in
/-- A bond with the first end in `X` is retained if and only if its image is. -/
lemma retained_iff (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) :
    G.lbMap c hc ∈ BlockFormDirichlet.retainedLayerBonds G.T' G.ΩD' ↔
      c ∈ BlockFormDirichlet.retainedLayerBonds G.T G.ΩD := by
  rcases Nat.eq_zero_or_pos c.scale with h0 | h0
  · show (G.T'.ef (G.τ.map (initialFine G.T c)) ∈ G.ΩD' ∧
        G.T'.bend c.1.1 (G.T'.ef (G.τ.map (initialFine G.T c))) (G.τ.σ c.1.2.2) ∈ G.ΩD') ↔
      (c.1.2.1 ∈ G.ΩD ∧ G.T.bend c.1.1 c.1.2.1 c.1.2.2 ∈ G.ΩD)
    have e : c.1.2.1 = G.T.ef (initialFine G.T c) := (ef_initialFine G.T c).symm
    have e0 : c.1.1 = 0 := h0
    rw [e, e0, ← SFBounds.ef_add_unit, ← SFBounds.ef_add_unit]
    exact and_congr (G.hDcorr _ hc) (G.hDstep _ hc _)
  · exact iff_of_true (retained_of_isWide G.hR' (isWide_oldSeq G.n G.hWd') _ h0)
      (retained_of_isWide G.hR (isWide_oldSeq G.n G.hWd) c h0)

variable {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
  {q : Cube G.T G.hM G.hR}

/-- A bond with the first end in `X` lies in `S_□` if and only if its image lies in `S_{τ□}`. -/
lemma biSsq_iff (hq : G.CubeOK U U' q) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) :
    G.lbMap c hc ∈ biSsq G.hD' (G.cm q) ↔ c ∈ biSsq G.hD q := by
  obtain ⟨hD1, hD2, hqn, href, hci, -⟩ := hq
  rw [mem_biSsq G.hD' hD2, mem_biSsq G.hD hD1, G.initialFine_lbMap]
  exact and_congr (G.retained_iff c hc) (G.τ.mem_enl_map G.hk G.hL rfl q (by omega) href hci 0 hc).symm

/-- **The restriction to `S_□` under the transport of the data.** -/
lemma restrBiS_transport (hq : G.CubeOK U U' q) (f : LBond G.T → Mat) :
    restrBonds (biSsq G.hD' (G.cm q)) (G.transportD f) = G.transportD (restrBonds (biSsq G.hD q) f) := by
  funext c'
  rw [restr_apply]
  by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := h
    rw [G.transportD_map, G.transportD_map, restr_apply]
    by_cases hm : c ∈ biSsq G.hD q
    · rw [if_pos ((G.biSsq_iff hq c hc).2 hm), if_pos hm]
    · rw [if_neg (fun h' => hm ((G.biSsq_iff hq c hc).1 h')), if_neg hm]
  · rw [G.transportD_nmem _ h, G.transportD_nmem _ h, ite_self]

/-- **`h̄_□` under the transport of the data.** -/
lemma biHop_transport (hq : G.CubeOK U U' q) (f : LBond G.T → Mat) :
    biHop G.hD' (G.cm q) (G.transportD f) = G.transportD (biHop G.hD q f) := by
  funext c'
  show ((biHbar G.hD' (G.cm q) c' : ℝ) : ℂ) • G.transportD f c' = G.transportD (biHop G.hD q f) c'
  by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := h
    rw [G.transportD_map, G.transportD_map]
    show ((hWDir _ G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' (G.lbMap c hc)) : ℝ) : ℂ) • f c =
      ((hWDir _ G.hM G.hR G.hD q (initialFine G.T c) : ℝ) : ℂ) • f c
    rw [G.initialFine_lbMap]
    by_cases h0 : hWDir _ G.hM G.hR G.hD q (initialFine G.T c) ≠ 0 ∨
        hWDir _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.map (initialFine G.T c)) ≠ 0
    · rw [G.hmapH hq _ hc h0]
    · push Not at h0
      rw [h0.1, h0.2]
  · rw [G.transportD_nmem _ h, G.transportD_nmem _ h, smul_zero]

/-- **The complement term `𝒵_□ = m h̄²_□a_c²(1 − π)` under the transport of the data.** -/
lemma zop_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) (m : ℝ) (hq : G.CubeOK U U' q)
    (f : LBond G.T → Mat) :
    zop hG m G.hD' (G.cm q) (G.transportD f) = G.transportD (zop hG m G.hD q f) := by
  funext c'
  show ((zcoef m G.hD' (G.cm q) c' : ℝ) : ℂ) • (G.transportD f c' - piProj hG (G.transportD f c')) =
    G.transportD (zop hG m G.hD q f) c'
  by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := h
    rw [G.transportD_map, G.transportD_map]
    show ((zcoef m G.hD' (G.cm q) (G.lbMap c hc) : ℝ) : ℂ) • (f c - piProj hG (f c)) =
      ((zcoef m G.hD q c : ℝ) : ℂ) • (f c - piProj hG (f c))
    have hz : zcoef m G.hD' (G.cm q) (G.lbMap c hc) = zcoef m G.hD q c := by
      unfold zcoef
      rw [G.ac_lbMap c hc]
      show m * hWDir _ G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' (G.lbMap c hc)) ^ 2 * c.ac ^ 2 =
        m * hWDir _ G.hM G.hR G.hD q (initialFine G.T c) ^ 2 * c.ac ^ 2
      rw [G.initialFine_lbMap]
      by_cases h0 : hWDir _ G.hM G.hR G.hD q (initialFine G.T c) ≠ 0 ∨
          hWDir _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.map (initialFine G.T c)) ≠ 0
      · rw [G.hmapH hq _ hc h0]
      · push Not at h0
        rw [h0.1, h0.2]
    rw [hz]
  · rw [G.transportD_nmem _ h, G.transportD_nmem _ h, piProj_zero, sub_zero, smul_zero]

/-- The data on `S_{τ□}` are the transports of data on `S_□`. -/
lemma biS_surj (hq : G.CubeOK U U' q) (w : LBond G.T' → Mat) (hw : restrBonds (biSsq G.hD' (G.cm q)) w = w) :
    ∃ u, restrBonds (biSsq G.hD q) u = u ∧ G.transportD u = w := by
  classical
  -- every bond of `S_{τ□}` is the image of a bond with the first end in `□̃⁰ ⊆ X`
  have hpre : ∀ c' ∈ biSsq G.hD' (G.cm q), ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c' := by
    intro c' hc'
    obtain ⟨hD1, hD2, hqn, href, hci, -⟩ := id hq
    have hmem := ((mem_biSsq G.hD' hD2 c').1 hc').2
    have hsub : enl q 0 ⊆ G.X := G.enl0_X hq
    have hsm4 : 4 * (0 + 1) * G.T.L ^ (G.T.mM + (q.1 : ℕ)) ≤ SequenceAverages.N0 G.T := by
      have := G.hsm
      have hT : SequenceAverages.N0 G.T = SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) := rfl
      have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
      show 4 * (0 + 1) * G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ _
      omega
    obtain ⟨z, hz, hzc⟩ := G.τ.enl_image G.hk G.hL rfl q (by omega) 0 hsub hsm4 hmem
    exact G.lbond_pre c' (hsub hz) hzc.symm
  refine ⟨fun c => if h : ∃ c' ∈ biSsq G.hD' (G.cm q), ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
    then w h.choose else 0, ?_, ?_⟩
  · funext c
    rw [restr_apply]
    by_cases h1 : c ∈ biSsq G.hD q
    · rw [if_pos h1]
    · have hn : ¬ ∃ c' ∈ biSsq G.hD' (G.cm q), ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c' := by
        rintro ⟨c', hc', hc2, hce⟩
        subst hce
        exact h1 ((G.biSsq_iff hq c hc2).1 hc')
      rw [if_neg h1, dif_neg hn]
  · funext c'
    by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
    · obtain ⟨c, hc, rfl⟩ := h
      rw [G.transportD_map]
      by_cases hm : G.lbMap c hc ∈ biSsq G.hD' (G.cm q)
      · have hex : ∃ c' ∈ biSsq G.hD' (G.cm q), ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c' :=
          ⟨_, hm, hc, rfl⟩
        rw [dif_pos hex]
        obtain ⟨-, hc2, he⟩ := hex.choose_spec
        rw [← he]
      · have hw0 : w (G.lbMap c hc) = 0 := by
          rw [← hw, restr_apply, if_neg hm]
        rw [hw0, dif_neg]
        rintro ⟨c', hc', hc2, rfl⟩
        exact hm hc'
    · rw [G.transportD_nmem _ h]
      have hm : c' ∉ biSsq G.hD' (G.cm q) := fun hm => h (hpre c' hm)
      rw [← hw, restr_apply, if_neg hm]

/-- The transport of the data is injective on the data on `S_□`. -/
lemma biS_inj (hq : G.CubeOK U U' q) (u : LBond G.T → Mat) (hu : restrBonds (biSsq G.hD q) u = u)
    (h0 : G.transportD u = 0) : u = 0 := by
  funext c
  rw [← hu, restr_apply]
  split_ifs with hm
  · have hc : initialFine G.T c ∈ G.X := G.enl0_X hq ((mem_biSsq G.hD hq.1 c).1 hm).2
    have := congrFun h0 (G.lbMap c hc)
    rwa [G.transportD_map] at this
  · rfl

end WGrid

end GridMaps
end CoreLean
