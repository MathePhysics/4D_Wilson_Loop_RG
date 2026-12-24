module

public import CoreLean.GridDG11
public import CoreLean.GridDG12
public import CoreLean.GridAxGood
public import CoreLean.GridU5

@[expose] public section

/-! # `lem:derived-grid-maps`, DG6f: the transports along the chains of the axial gauge

* `mem_of_detBlock`: the fine points of a determining block of a positive scale lie in a support with its collar.
* `trans_agreeP₂`: the transports of configurations agreeing along `σ` on a box agree, for equal block radii given by an
  equation.
* `WGrid.chainTransport_map`: the transport at the chain site over a fine lattice site `s ∈ X` of the reblocked minimal
  sequence of `Z` equals the transport at the chain site over `τ(s)` of that of `Z'`, for a supported field and its
  push-forward (`supported_agree`, `Mpow_agreeP₂`, `trans_agreeP₂`); for `σ ≠ 1` the averages are good there (`AxGood`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths

variable {N : ℕ}

/-- **The fine points of a determining block of a positive scale lie in a support with its collar.** -/
lemma mem_of_detBlock (S : SeqDom) {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (p : BPt S) (hp : 0 < p.val.1) {s : Site (SequenceAverages.N0 S)}
    (hs : S.ef s ∈ S.Δy p.val) : s ∈ W := by
  by_contra h
  have hb : s ∉ bondsOf W 0 := fun hb => h hb.1
  have h0 := (support_off_bond_determining_zero S hW hRM 0 s hb).1
  rw [determiningBlockOfFine_eq S s p hs] at h0
  omega

/-- **The transports of configurations agreeing along `σ` on a box agree**, the block radii being equal by `hhh`. -/
lemma trans_agreeP₂ {σ : Equiv.Perm (Fin 4)} (hh hh' : ℕ) (hhh : hh' = hh) {n n' : ℕ} [NeZero n] [NeZero n']
    {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ} (hA : AgreeP σ V V' y y' R)
    (hR : 4 * hh + 1 ≤ R) (hg : σ = 1 ∨ RelativeAverage.GoodAt V y hh) (x : Pts hh) :
    RelativeAverage.trans V' y' hh' (cast (congrArg Pts hhh).symm ((dirP σ).ptsP x)) =
      RelativeAverage.trans V y hh x := by
  subst hhh
  exact trans_agreeP hA hh' hR hg x

/-- Every point of a block is the image of a point under the permutation, the block radii being equal by `hhh`. -/
lemma exists_ptsP (σ : Equiv.Perm (Fin 4)) (hh hh' : ℕ) (hhh : hh' = hh) (x' : Pts hh') :
    ∃ x : Pts hh, cast (congrArg Pts hhh).symm ((dirP σ).ptsP x) = x' := by
  subst hhh
  exact ⟨((dirP σ).ptsEquiv hh').symm x', ((dirP σ).ptsEquiv hh').apply_symm_apply x'⟩

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  (hm₁ : m₁ ≤ mc) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

local notation "A" => retainedBaseReblock (minimalSeq G.T m₁ mc Z m hm hmc) m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' m₁ mc Z' m hm' hmc') m₁ hm₁ (retained_base_cells hm₁)

include hW in
/-- **The transports at corresponding chain sites agree** for a supported field and its push-forward, for `σ = 1` or
the average good at the chain site. -/
theorem chainTransport_map [NeZero N] (U : SupportedConfig G.T W N) {j : ℕ} (hj : j + 1 ≤ m)
    (hmM : m ≤ G.T.mM + G.n + 1) {s : Site (SequenceAverages.N0 G.T)} (hs : s ∈ G.X)
    (hlat : InLat G.T.L (j + 1) s)
    (hr : 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T)
    (hr' : 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
      SequenceAverages.N0 G.T')
    (hg : G.τ.σ = 1 ∨ RelativeAverage.GoodAt (averaged (A) (supportedConfigValue (A) W U) j)
      (up (SequenceAverages.hS (A)) (A).mT (A).k j (crd (A) (j + 1) ((A).ef s))) (SequenceAverages.hS (A)))
    (x : Pts (SequenceAverages.hS (A))) :
    blockTransport .mean (averaged (A') (supportedConfigValue (A') (G.τ.map '' W) (G.pushSupp hW U)) j)
        (up (SequenceAverages.hS (A')) (A').mT (A').k j (crd (A') (j + 1) ((A').ef (G.τ.map s))))
        (SequenceAverages.hS (A')) (cast (congrArg Pts G.hS_eq).symm ((dirP G.τ.σ).ptsP x)) =
      blockTransport .mean (averaged (A) (supportedConfigValue (A) W U) j)
        (up (SequenceAverages.hS (A)) (A).mT (A).k j (crd (A) (j + 1) ((A).ef s)))
        (SequenceAverages.hS (A)) x := by
  have hjk : j + 1 ≤ G.T.k := le_trans hj hm
  have hjk' : j + 1 ≤ G.T'.k := le_trans hj hm'
  have hlat' : InLat G.T'.L (j + 1) (G.τ.map s) := by
    have h : InLat G.T'.L (j + 1) (ofs (G.τ.map s) 0) :=
      (G.inLat_ofs_iff (j := j + 1) (by omega) hjk hjk' hs 0).1 (by rw [GridMaps.ofs_zero]; exact hlat)
    rwa [GridMaps.ofs_zero] at h
  have hu : upN (SequenceAverages.hS (A)) (A).mT (A).k j
      (up (SequenceAverages.hS (A)) (A).mT (A).k j (crd (A) (j + 1) ((A).ef s))) = s :=
    upN_crd (A) (j + 1) hjk s hlat
  have hu' : upN (SequenceAverages.hS (A')) (A').mT (A').k j
      (up (SequenceAverages.hS (A')) (A').mT (A').k j (crd (A') (j + 1) ((A').ef (G.τ.map s)))) = G.τ.map s :=
    upN_crd (A') (j + 1) hjk' (G.τ.map s) hlat'
  have hA0 : AgreeP G.τ.σ (supportedConfigValue (A) W U)
      (supportedConfigValue (A') (G.τ.map '' W) (G.pushSupp hW U)) s (G.τ.map s)
      (radL (SequenceAverages.hS (A)) j (4 * SequenceAverages.hS (A) + 1)) :=
    G.supported_agree hW U _ (fun μ y hy => G.scv_push hW U hy) hs hr hr'
  have hM := Mpow_agreeP₂ (σ := G.τ.σ) (SequenceAverages.hS (A)) (SequenceAverages.hS (A')) G.hS_eq (fun _ => True)
    (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ))
    (supportedConfigValue (A) W U) (supportedConfigValue (A') (G.τ.map '' W) (G.pushSupp hW U)) j
    (show j ≤ G.T.k by omega) (show j ≤ G.T'.k by omega)
    (up (SequenceAverages.hS (A)) (A).mT (A).k j (crd (A) (j + 1) ((A).ef s)))
    (up (SequenceAverages.hS (A')) (A').mT (A').k j (crd (A') (j + 1) ((A').ef (G.τ.map s))))
    (4 * SequenceAverages.hS (A) + 1) (by rw [hu, hu']; exact hA0)
  exact trans_agreeP₂ (SequenceAverages.hS (A)) (SequenceAverages.hS (A')) G.hS_eq hM le_rfl hg x

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  (hm₁ : m₁ ≤ mc)

local notation "A" => retainedBaseReblock (minimalSeq G.T m₁ mc Z m hm hmc) m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' m₁ mc Z' m hm' hmc') m₁ hm₁ (retained_base_cells hm₁)

/-- **A fine site of `X` lies in a determining block about a site of `X` iff the images do.** -/
theorem Δy_map_iff {s x : Site (SequenceAverages.N0 G.T)} (hs : s ∈ G.X) (hx : x ∈ G.X) (i : ℕ) :
    (A).ef s ∈ (A).Δy (i, (A).ef x) ↔ (A').ef (G.τ.map s) ∈ (A').Δy (i, (A').ef (G.τ.map x)) := by
  rw [SeqDom.mem_Δy, SeqDom.mem_Δy]
  simp only [Lattices.Δ, mem_cell]
  have e1 : ‖(A).ef s - (A).ef x‖ = (Blocks.dinf s x : ℝ) * SequenceAverages.a0 (A) := norm_ef_sub (S := A) s x
  have e2 : ‖(A').ef (G.τ.map s) - (A').ef (G.τ.map x)‖ =
      (Blocks.dinf (G.τ.map s) (G.τ.map x) : ℝ) * SequenceAverages.a0 (A') := norm_ef_sub (S := A') _ _
  rw [G.τ.dinf_map hs hx] at e2
  have ha : SequenceAverages.a0 (A') = SequenceAverages.a0 (A) := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have hsp : sp (A').L (A').k i = sp (A).L (A).k i := by
    show sp G.S'.L G.S'.k i = sp G.S.L G.S.k i
    rw [G.hL, G.hk]
  rw [e1, e2, ha, hsp]
  exact ⟨fun h => ⟨h.1, SeqDom.ef_mem_TL0 _ _⟩, fun h => ⟨h.1, SeqDom.ef_mem_TL0 _ _⟩⟩

/-- **A site of `X` lies in `Γ_i` iff its image does.** -/
theorem Γ_map_iff
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (i : ℕ) :
    (A).ef x ∈ (A).Γ i ↔ (A').ef (G.τ.map x) ∈ (A').Γ i := by
  have hΩi : (A).ef x ∈ (A).Ω i ↔ (A').ef (G.τ.map x) ∈ (A').Ω i :=
    G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hx i
  have hΩi1 : (A).ef x ∈ (A).Ω (i + 1) ↔ (A').ef (G.τ.map x) ∈ (A').Ω (i + 1) :=
    G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hx (i + 1)
  unfold SeqDom.Γ
  simp only [Set.mem_sdiff, Set.mem_inter_iff]
  by_cases hi : i ≤ m
  · have h1 : InLat G.T.L i x ↔ InLat G.T'.L i (G.τ.map x) := by
      have : InLat G.T.L i (ofs x 0) ↔ InLat G.T'.L i (ofs (G.τ.map x) 0) :=
        G.inLat_ofs_iff (j := i) (by omega) (by omega) (by omega) hx 0
      rwa [GridMaps.ofs_zero, GridMaps.ofs_zero] at this
    have h2 := inLat_iff (A).Lpos (SequenceAverages.N0_eq (A)) (j := i) x
    have h3 := inLat_iff (A').Lpos (SequenceAverages.N0_eq (A')) (j := i) (G.τ.map x)
    have hT : (A).ef x ∈ (A).TL i ↔ (A').ef (G.τ.map x) ∈ (A').TL i := h2.symm.trans (h1.trans h3)
    rw [hΩi, hT, hΩi1]
  · have e : (A).Ω i = ∅ := by
      show (minimalSeq G.T m₁ mc Z m hm hmc).Ω i = ∅
      exact minimalSeq_Ω_of_lt hm hmc (by omega)
    have e' : (A').Ω i = ∅ := by
      show (minimalSeq G.T' m₁ mc Z' m hm' hmc').Ω i = ∅
      exact minimalSeq_Ω_of_lt hm' hmc' (by omega)
    rw [e, e']
    simp

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  (hm₁ : m₁ ≤ mc) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

local notation "A" => retainedBaseReblock (minimalSeq G.T m₁ mc Z m hm hmc) m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' m₁ mc Z' m hm' hmc') m₁ hm₁ (retained_base_cells hm₁)

/-- A point of `Ω_i`, `i ≥ 1`, of the minimal sequence of `Z` has `i ≤ m` and its fine site in `X`. -/
lemma detPt_fine
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    {i : ℕ} (hi : 1 ≤ i) {p : Tor (ellT G.T.L G.T.mT)} (hp : p ∈ (A).Ω i) (hpT : p ∈ (A).TL 0) :
    i ≤ m ∧ crd (A) 0 p ∈ G.X ∧ (A).ef (crd (A) 0 p) = p := by
  have hef := CoreLean.BlockFormDirichlet.LayerBump.ef_crd0 (A) hpT
  have him : i ≤ m := by
    by_contra h
    have e : (A).Ω i = ∅ := by
      show (minimalSeq G.T m₁ mc Z m hm hmc).Ω i = ∅
      exact minimalSeq_Ω_of_lt hm hmc (by omega)
    rw [e] at hp
    exact hp
  refine ⟨him, hΩX i hi him ?_, hef⟩
  have hp' : (A).ef (crd (A) 0 p) ∈ (minimalSeq G.T m₁ mc Z m hm hmc).Ω i := by rw [hef]; exact hp
  rw [minimalSeq_Ω hm hmc him] at hp'
  exact hp'

include hW in
/-- **A supported field is in the axial gauge iff its push-forward is**, for `σ = 1` or a field good on its chains. -/
theorem axial_iff [NeZero N]
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1)
    (hcol : SupportCollar (A) W) (hcol' : SupportCollar (A') (G.τ.map '' W))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hRM' : 2 * (A').L ≤ (A').R * (A').L ^ (A').mM)
    (hr : ∀ j < m, 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T')
    (U : SupportedConfig G.T W N) (hg : G.τ.σ = 1 ∨ AxGood (A) (supportedConfigValue (A) W U)) :
    IsAxialGauge (A) (supportedConfigValue (A) W U) ↔
      IsAxialGauge (A') (supportedConfigValue (A') (G.τ.map '' W) (G.pushSupp hW U)) := by
  have hk : (A').k = (A).k := G.hk
  constructor
  · intro h y' j hj z' hz' x'
    obtain ⟨⟨i, p'⟩, hik', hΓ'⟩ := y'
    have hi1 : 1 ≤ i := by simp only at hj; omega
    have hp'Ω : p' ∈ (A').Ω i := hΓ'.1.1
    have hp'T : p' ∈ (A').TL 0 := SFBounds.T_zero_of_mem (A') hΓ'.1.2
    -- the fine site of `p'` and its preimage
    have hef' := CoreLean.BlockFormDirichlet.LayerBump.ef_crd0 (A') hp'T
    have him : i ≤ m := by
      by_contra hc
      have e : (A').Ω i = ∅ := by
        show (minimalSeq G.T' m₁ mc Z' m hm' hmc').Ω i = ∅
        exact minimalSeq_Ω_of_lt hm' hmc' (by omega)
      rw [e] at hp'Ω
      exact hp'Ω
    have hmem : crd (A') 0 p' ∈ G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i := by
      have : (A').ef (crd (A') 0 p') ∈ (minimalSeq G.T' m₁ mc Z' m hm' hmc').Ω i := by rw [hef']; exact hp'Ω
      rw [minimalSeq_Ω hm' hmc' him] at this
      exact this
    rw [hΩ i hi1 him] at hmem
    obtain ⟨xp, hxpΩ, hxpe⟩ := hmem
    have hxp : xp ∈ G.X := hΩX i hi1 him hxpΩ
    have hp'e : p' = (A').ef (G.τ.map xp) := by rw [hxpe, hef']
    subst hp'e
    -- the determining point of the first setting
    have hΓ : (A).ef xp ∈ (A).Γ i := (G.Γ_map_iff hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hmM hxp i).2 hΓ'
    let y : BPt (A) := ⟨(i, (A).ef xp), by show i ≤ (A).k; rw [← hk]; exact hik', hΓ⟩
    -- the chain site
    have hjk' : j + 1 ≤ (A').k := by simp only at hj; omega
    have hjk : j + 1 ≤ (A).k := by rw [← hk]; exact hjk'
    have hs'e : levelPoint (A') (j + 1) z' =
        (A').ef (upN (SequenceAverages.hS (A')) (A').mT (A').k (j + 1) z') :=
      levelPoint_eq_ef (A') hjk' z'
    have hs'W : upN (SequenceAverages.hS (A')) (A').mT (A').k (j + 1) z' ∈ G.τ.map '' W :=
      mem_of_detBlock (A') hcol' hRM' ⟨(i, (A').ef (G.τ.map xp)), hik', hΓ'⟩ (by simp only; omega)
        (by rw [← hs'e]; exact hz')
    obtain ⟨s, hsW, hse⟩ := hs'W
    have hs : s ∈ G.X := hW hsW
    have hlat' : InLat G.T'.L (j + 1) (G.τ.map s) := by
      rw [hse]; exact GridMaps.inLat_upN (A') hjk' z'
    have hlat : InLat G.T.L (j + 1) s := by
      have := (G.inLat_ofs_iff (j := j + 1) (by simp only at hj; omega) hjk hjk' hs 0).2
        (show InLat G.T'.L (j + 1) (ofs (G.τ.map s) 0) by rw [GridMaps.ofs_zero]; exact hlat')
      rwa [GridMaps.ofs_zero] at this
    have hz'e : z' = crd (A') (j + 1) ((A').ef (G.τ.map s)) := by
      rw [hse, ← hs'e, RetainedInteriorStraddling.levelCoordinates (A') hjk']
    have hsT : (A).ef s ∈ (A).TL (j + 1) :=
      (inLat_iff (A).Lpos (SequenceAverages.N0_eq (A)) (j := j + 1) s).1 hlat
    have hz : levelPoint (A) (j + 1) (crd (A) (j + 1) ((A).ef s)) ∈ (A).Δy y.val := by
      rw [levelPoint_crd (A) hjk hsT]
      refine (G.Δy_map_iff hm hm' hmc hmc' Z Z' hm₁ hs hxp i).2 ?_
      rw [hse, ← hs'e]
      exact hz'
    obtain ⟨x, rfl⟩ := exists_ptsP G.τ.σ (SequenceAverages.hS (A)) (SequenceAverages.hS (A')) G.hS_eq x'
    have h1 := h y j hj (crd (A) (j + 1) ((A).ef s)) hz x
    rw [hz'e]
    exact (G.chainTransport_map hm hm' hmc hmc' Z Z' hm₁ hW U (by simp only at hj; omega) hmM hs hlat
      (hr j (by simp only at hj; omega)).1 (hr j (by simp only at hj; omega)).2
      (hg.imp id fun hg => hg y j hj _ hz) x).trans h1
  · intro h y j hj z hz x
    obtain ⟨⟨i, p⟩, hik, hΓ⟩ := y
    have hi1 : 1 ≤ i := by simp only at hj; omega
    obtain ⟨him, hxp, hef⟩ := G.detPt_fine hm hmc Z hm₁ hΩX hi1 hΓ.1.1 (SFBounds.T_zero_of_mem (A) hΓ.1.2)
    generalize crd (A) 0 p = xp at hxp hef
    subst hef
    have hΓ' : (A').ef (G.τ.map xp) ∈ (A').Γ i :=
      (G.Γ_map_iff hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hmM hxp i).1 hΓ
    let y' : BPt (A') := ⟨(i, (A').ef (G.τ.map xp)), by show i ≤ (A').k; rw [hk]; exact hik, hΓ'⟩
    have hjk : j + 1 ≤ (A).k := by simp only at hj; omega
    have hjk' : j + 1 ≤ (A').k := by rw [hk]; exact hjk
    obtain ⟨s, hs_def⟩ : ∃ s : Site (SequenceAverages.N0 G.T),
        s = upN (SequenceAverages.hS (A)) (A).mT (A).k (j + 1) z := ⟨_, rfl⟩
    have hse : levelPoint (A) (j + 1) z = (A).ef s := by
      rw [hs_def]; exact levelPoint_eq_ef (A) hjk z
    have hsW : s ∈ W := mem_of_detBlock (A) hcol hRM ⟨(i, (A).ef xp), hik, hΓ⟩ (by simp only; omega)
      (by rw [← hse]; exact hz)
    have hs : s ∈ G.X := hW hsW
    have hlat : InLat G.T.L (j + 1) s := by rw [hs_def]; exact GridMaps.inLat_upN (A) hjk z
    have hlat' : InLat G.T'.L (j + 1) (G.τ.map s) := by
      have : InLat G.T'.L (j + 1) (ofs (G.τ.map s) 0) :=
        (G.inLat_ofs_iff (j := j + 1) (by simp only at hj; omega) hjk hjk' hs 0).1
        (by rw [GridMaps.ofs_zero]; exact hlat)
      rwa [GridMaps.ofs_zero] at this
    have hze : z = crd (A) (j + 1) ((A).ef s) := by
      rw [← hse, RetainedInteriorStraddling.levelCoordinates (A) hjk]
    have hsT' : (A').ef (G.τ.map s) ∈ (A').TL (j + 1) :=
      (inLat_iff (A').Lpos (SequenceAverages.N0_eq (A')) (j := j + 1) (G.τ.map s)).1 hlat'
    have hz' : levelPoint (A') (j + 1) (crd (A') (j + 1) ((A').ef (G.τ.map s))) ∈ (A').Δy y'.val := by
      rw [levelPoint_crd (A') hjk' hsT']
      refine (G.Δy_map_iff hm hm' hmc hmc' Z Z' hm₁ hs hxp i).1 ?_
      rw [← hse]
      exact hz
    have h1 := h y' j hj (crd (A') (j + 1) ((A').ef (G.τ.map s))) hz'
      (cast (congrArg Pts G.hS_eq).symm ((dirP G.τ.σ).ptsP x))
    subst hze
    have key := G.chainTransport_map hm hm' hmc hmc' Z Z' hm₁ hW U (by simp only at hj; omega) hmM hs hlat
      (hr j (by simp only at hj; omega)).1 (hr j (by simp only at hj; omega)).2
      (hg.imp id fun hg => hg ⟨(i, (A).ef xp), hik, hΓ⟩ j hj _ hz) x
    exact key.symm.trans h1
end WGrid

end GridMaps
end CoreLean
