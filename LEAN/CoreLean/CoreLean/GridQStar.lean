module

public import CoreLean.LocalUnitsStar
public import CoreLean.GridQData

@[expose] public section

/-! # `Q^*` on the bonds of the layers under grid maps

`Q^*` is the transpose of `Q`; its entries are pairings of the data with `Q` of the forms concentrated on one bond
(`QseqStar_entry`). The transport carries the concentrated forms (`sgl_transport`) and the pairings of data supported
near a cube (`pairLB_transport`), so `Q^*` commutes with the transports on such data (`QseqStar_transport`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid)

/-- **The transport of a form concentrated on one bond** is the form concentrated on the image bond. -/
lemma sgl_transport (i : Fin 4) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (E : Mat) :
    G.τ.transportF1 G.X (SFBounds.sgl G.T i x E) = SFBounds.sgl G.T' (G.τ.σ i) (G.τ.map x) E := by
  classical
  funext μ' y'
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  rw [GridMap.transportF1_apply]
  by_cases hy : ∃ z, z ∈ G.X ∩ G.X ∧ G.τ.map z = y'
  · obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hy
    rw [G.τ.transportL_map_mem _ hz hz]
    simp only [SFBounds.sgl]
    have hiff : G.τ.map z = G.τ.map x ↔ z = x := ⟨fun h => G.τ.injOn hz hx h, fun h => by rw [h]⟩
    simp only [hiff, G.τ.σ.injective.eq_iff]
  · rw [G.τ.transportL_nmem _ hy]
    simp only [SFBounds.sgl]
    have hne : ¬ (G.τ.σ μ = G.τ.σ i ∧ y' = G.τ.map x) := by
      rintro ⟨-, rfl⟩
      exact hy ⟨x, ⟨hx, hx⟩, rfl⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- The spacings of a bond and of its image agree. -/
lemma ac_lbMap (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) : (G.lbMap c hc).ac = c.ac := by
  show sp G.S'.L G.S'.k c.1.1 = sp G.S.L G.S.k c.1.1
  rw [G.hL, G.hk]

/-- The sites within `5L^{m_w+j}` of the centre of a cube of the level `j` with `CubeOK` lie in `X`. -/
lemma near2_X {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ 5 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) : z ∈ G.X := by
  have h9 := G.hρB9 _ hq.2.2.1
  have hL1 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  have := (G.box_gen hq hz (r := 0) (by omega) 0 (fun i => by simp)).1
  rwa [ofs_zero] at this

/-- **The bonds of the layers near a cube**: of a scale at most one above its level `j`, with the initial site within
`5L^{m_w+j}` of the centre (the bonds read by the averages near `□̃⁰`, `lbond_reach_scale_le`). -/
def NearB (q : Cube G.T G.hM G.hR) (c : LBond G.T) : Prop :=
  c.1.1 ≤ (q.1 : ℕ) + 1 ∧
    ∀ i, |(initialFine G.T c i - ciSite q i).valMinAbs| ≤ 5 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)

/-- **The pairing of transported data**: for data `ν` on the bonds with their initial site in `□̃⁰`, and data `g`, `g'`
which agree at the bonds and their images, `(τ_*ν, g')_w = (ν, g)_w`. -/
lemma pairLB_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (ν g : LBond G.T → Mat) (g' : LBond G.T' → Mat) (hν : ∀ c, ν c ≠ 0 → G.NearB q c)
    (hg : ∀ c (hc : initialFine G.T c ∈ G.X), G.NearB q c → g' (G.lbMap c hc) = g c) :
    SequenceIndex.pairLB G.T' N (G.transportD ν) g' = SequenceIndex.pairLB G.T N ν g := by
  have hsub := fun {c : LBond G.T} (hc : G.NearB q c) => G.near2_X hq (z := initialFine G.T c) hc.2
  rw [WalkFamilies.pairLB_apply', WalkFamilies.pairLB_apply']
  symm
  refine Finset.sum_bij_ne_zero (fun c _ hne => G.lbMap c (hsub (c := c) (hν c fun h0 => hne (by rw [h0]; simp [ntr]))))
    (fun _ _ _ => Finset.mem_univ _) (fun c₁ _ _ c₂ _ _ h => G.lbMap_inj _ _ h) (fun c' _ hne => ?_)
    (fun c _ hne => ?_)
  · have hν' : G.transportD ν c' ≠ 0 := fun h0 => hne (by rw [h0]; simp [ntr])
    have hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c' := by
      by_contra hn
      exact hν' (G.transportD_nmem ν hn)
    obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportD_map] at hν'
    have hc0 := hν c hν'
    refine ⟨c, Finset.mem_univ _, fun h0 => hne ?_, rfl⟩
    rw [G.ac_lbMap, G.transportD_map, hg c hc hc0]
    exact h0
  · have hc0 := hν c fun h0 => hne (by rw [h0]; simp [ntr])
    rw [G.ac_lbMap, G.transportD_map, hg c _ hc0]

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **`Q^*` commutes with the transports** on the data which vanish outside the bonds with their initial site in `□̃⁰`
of a cube with `CubeOK`. -/
theorem QseqStar_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (ν : LBond G.T → Mat) (hν : ∀ c, ν c ≠ 0 → G.NearB q c) :
    SequenceAverages.QseqStar G.T' (fun _ => True) (fun W => LogM (W : Mat)) U' (G.transportD ν) =
      G.τ.transportF1 G.X (SequenceAverages.QseqStar G.T (fun _ => True) (fun W => LogM (W : Mat)) U ν) := by
  have hqn := hq.2.2.1
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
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
  have h9 := G.hρB9 _ hqn
  funext i' x'
  obtain ⟨i, rfl⟩ := G.τ.σ.surjective i'
  rw [GridMap.transportF1_apply]
  ext a b
  rw [WalkFamilies.QseqStar_entry]
  show _ = G.τ.transportL G.X (SequenceAverages.QseqStar G.T (fun _ => True) (fun W => LogM (W : Mat)) U ν i) x' a b
  by_cases hx' : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = x'
  · obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hx'
    rw [G.τ.transportL_map_mem _ hx hx, WalkFamilies.QseqStar_entry, ← G.sgl_transport i hx,
      G.pairLB_transport hq ν _ _ hν fun c hc hc0 => G.Q_near hq _ c hc hc0.1 hc0.2]
    show _ * (((((SequenceAverages.a0 G.T' : ℝ) : ℂ)) ^ 4)⁻¹ * _) = _ * (((((SequenceAverages.a0 G.T : ℝ) : ℂ)) ^ 4)⁻¹ * _)
    rw [G.a0_eq]
  · rw [G.τ.transportL_nmem _ hx']
    have hp : SequenceIndex.pairLB G.T' N (G.transportD ν)
        (SequenceAverages.Qseq G.T' (fun _ => True) (fun W => LogM (W : Mat)) U'
          (SFBounds.sgl G.T' (G.τ.σ i) x' (Matrix.single b a 1))) = 0 := by
      rw [G.pairLB_transport hq ν 0 _ hν fun c hc hc0 => ?_, map_zero]
      -- `Q'` of the concentrated form vanishes at the images of the bonds near `q`
      have hlat' := G.lbond_inLat' c hc
      have hjn := G.lbond_scale_le c
      have hkT' : c.1.1 ≤ G.T'.k := by have := G.hjk; show c.1.1 ≤ G.S'.k; rw [G.hk]; omega
      have e2 : upN (SequenceAverages.hS G.T') G.T'.mT G.T'.k c.1.1
          (SequenceAverages.crd G.T' (G.lbMap c hc).1.1 (G.T'.ef (G.τ.map (initialFine G.T c)))) =
          G.τ.map (initialFine G.T c) := upN_crd G.T' c.1.1 hkT' _ hlat'
      have hrad : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ 4 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
        exact_mod_cast G.radL_le_Pq hc0.1
      have hbox := G.box_gen hq hc0.2 (r := ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ)) (by omega)
      rw [Qseq_bond, G.initialFine_lbMap]
      refine Qcomp_zero_of_box (SequenceAverages.hS G.T') U' _ (G.n + 1) G.lev_small'' c.1.1 hkT' (by omega) _
        (fun v hv μ => ?_) _
      rw [e2]
      have hv0 : ∀ i, |v i| ≤ ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) := by rwa [← G.hS_eq]
      have hs : ∀ j, 2 * |v j| < (SequenceAverages.N0 G.T : ℤ) := fun j => by have := hv0 j; omega
      have hs' : ∀ j, 2 * |v j| < (SequenceAverages.N0 G.T' : ℤ) := fun j => by have := hv0 j; omega
      have hwX := (hbox (v ∘ G.τ.σ) fun i => hv0 _).1
      have e3 : (v ∘ G.τ.σ) ∘ G.τ.σ.symm = v := by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      have e4 := G.τ.map_ofs (G.near2_X hq hc0.2) hwX (fun j => hs _) (fun j => hs' _)
      rw [e3] at e4
      rw [← e4]
      simp only [SFBounds.sgl]
      have hne : ¬ (μ = G.τ.σ i ∧ G.τ.map (ofs (initialFine G.T c) (v ∘ G.τ.σ)) = x') := by
        rintro ⟨-, h⟩
        exact hx' ⟨_, ⟨hwX, hwX⟩, h⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    rw [hp]
    simp

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **`h̄²_□` under the transport of the data.** -/
lemma hbar2_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (ν : LBond G.T → Mat) :
    ConcretePairing.mulW (fun c : LBond G.T' =>
        (((hWDir _ G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' c)) ^ 2 : ℝ) : ℂ)) (G.transportD ν) =
      G.transportD (ConcretePairing.mulW (fun c : LBond G.T =>
        (((hWDir _ G.hM G.hR G.hD q (initialFine G.T c)) ^ 2 : ℝ) : ℂ)) ν) := by
  funext c'
  show (((hWDir _ G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' c')) ^ 2 : ℝ) : ℂ) • G.transportD ν c' = _
  by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportD_map, G.transportD_map, G.initialFine_lbMap]
    show _ = (((hWDir _ G.hM G.hR G.hD q (initialFine G.T c)) ^ 2 : ℝ) : ℂ) • ν c
    by_cases h0 : hWDir _ G.hM G.hR G.hD q (initialFine G.T c) ≠ 0 ∨
        hWDir _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.map (initialFine G.T c)) ≠ 0
    · rw [G.hmapH hq _ hc h0]
    · push Not at h0
      rw [h0.1, h0.2]
  · rw [G.transportD_nmem _ hex, G.transportD_nmem _ hex, smul_zero]

/-- **`eq:walk-locality` for `Q^*h̄²_□`** (`lem:local-units`(ii)): data on the bonds of the layers to `1`-forms. -/
theorem famTransport_luQs [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk G.transportD (G.τ.transportF1 (N := N) G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (SequenceAverages.QseqStar G.T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ
          ConcretePairing.mulW (fun c : LBond G.T =>
            (((hWDir _ G.hM G.hR G.hD q.1 (initialFine G.T c)) ^ 2 : ℝ) : ℂ))))
      (G.ω1' RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (SequenceAverages.QseqStar G.T' (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ
          ConcretePairing.mulW (fun c : LBond G.T' =>
            (((hWDir _ G.hM' G.hR' G.hD' q.1 (initialFine G.T' c)) ^ 2 : ℝ) : ℂ)))) :=
  G.famTransport_one _ _ 𝔔 RW _ _ fun q q' hq' Φ Φ' hok ν => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    rw [G.hbar2_transport hok ν]
    have hL1 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + ((q.1).1 : ℕ)) : ℕ) : ℤ) := by positivity
    refine G.QseqStar_transport hok _ fun c hc => ?_
    have hz : initialFine G.T c ∈ enl q.1 0 := hWDir_ne_enl G.hD q.1 fun h0 => hc (by
      show (((hWDir _ G.hM G.hR G.hD q.1 (initialFine G.T c)) ^ 2 : ℝ) : ℂ) • ν c = 0
      rw [h0]
      simp)
    refine ⟨G.lbond_reach_scale_le hok c hz (v := 0) (fun i => by simp) (ofs_zero _).symm, fun i => ?_⟩
    exact (G.enl0_near hok hz i).trans (by omega)

end WGrid

end GridMaps
end CoreLean
