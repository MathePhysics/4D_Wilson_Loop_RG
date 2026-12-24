module

public import CoreLean.GP1
public import CoreLean.GU2
public import CoreLean.GR1
public import CoreLean.GS1
public import CoreLean.GridUnitsV
public import CoreLean.GridGW

@[expose] public section

/-! # The families of one cube of the family of `G` under grid maps

`eq:walk-locality` for the families of one cube of the family of `G` (`thm:walk-structure`, `lem:g-walks`), from the
identities of their terms at the cubes with `CubeOK` (GridGW) by `WGrid.famTransport_oner`.
* `WGrid.famTransport_gwF`, `WGrid.gwG_transport`, `WGrid.famTransport_gwG`, `WGrid.gwZP_transport`,
  `WGrid.gwZU_transport`, `WGrid.enl1_near`, `WGrid.Qsd_transport2`, `WGrid.gwQ1E_transport`, `WGrid.gwZR_transport`,
  `WGrid.gwZR2_transport`, `WGrid.GHL_transport`, `WGrid.HL_supp_enl`, `WGrid.HL_transport_pt`, `WGrid.gwK_transport`,
  `WGrid.D0_ball_transport`, `WGrid.PsD_P0`, `WGrid.PsD_supp`, `WGrid.PsD_transport`, `WGrid.gwQ_transport`, `WGrid.gwC_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **`eq:walk-locality` for the family of one cube of `F_□ = h_□G_□h_□`** (the family `G₀`), for `R_d + 2P ≤ ρ_B`. -/
theorem famTransport_gwF [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeG G.hD (fun q _ U => gwF G.hM G.hR G.hme G.heM G.hD hG U q) q.1 Φ)
      (cubeWalk G.hD' RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeG G.hD' (fun q _ U => gwF G.hM' G.hR' G.hme G.heM' G.hD' hG U q) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 0 (Nat.zero_le RW) (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeG, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwF_transport hG hok (hρd _ hok.2.2.1) f

/-- **`𝒢_□ = D^*_𝐔h_□G_□h_□` at corresponding cubes**: the term of the image cube applied to the transported form is
the transported term, for `R_d + 2P ≤ ρ_B`. -/
theorem gwG_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR}
    (hq : G.CubeOK U U' q) (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (u : Form1 N (SequenceAverages.N0 G.T)) :
    gwG hG G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (G.τ.transportF1 G.X u) =
      G.τ.transportL G.X (gwG hG G.hM G.hR G.hme G.heM G.hD U q u) := by
  -- `F_□u` vanishes where `h_□` does
  have hw : ∀ μ x, gwF G.hM G.hR G.hme G.heM G.hD hG U q u μ x ≠ 0 → x ∈ enl q 0 := fun μ x hx =>
    hWDir_ne_enl G.hD q fun h0 => hx (by simp [gwF, HL_apply, hmul]; exact Or.inl h0)
  show Ds1 ((SequenceAverages.a0 G.T' : ℝ) : ℂ) U'
      (gwF G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportF1 G.X u)) =
    G.τ.transportL G.X (Ds1 ((SequenceAverages.a0 G.T : ℝ) : ℂ) U (gwF G.hM G.hR G.hme G.heM G.hD hG U q u))
  rw [G.gwF_transport hG hq hρd u]
  generalize gwF G.hM G.hR G.hme G.heM G.hD hG U q u = F at hw ⊢
  rw [Ds1_eq, Ds1_eq, map_sum, ← Equiv.sum_comp G.τ.σ]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, GridMap.transportF1_apply, G.a0_eq]
  exact congrArg (((SequenceAverages.a0 G.T : ℝ) : ℂ)⁻¹ • ·) (G.diffSel_transport hq _ (hw μ) (some (true, μ)))

/-- **`eq:walk-locality` for the family of one cube of `𝒢_□ = D^*_𝐔h_□G_□h_□`** (walks `(□, 0)`), for
`R_d + 2P ≤ ρ_B`. -/
theorem famTransport_gwG [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeG G.hD (fun q _ U => gwG hG G.hM G.hR G.hme G.heM G.hD U q) q.1 Φ)
      (cubeWalk G.hD' RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeG G.hD' (fun q _ U => gwG hG G.hM' G.hR' G.hme G.heM' G.hD' U q) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 0 (Nat.zero_le RW) (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeG, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwG_transport hG hok (hρd _ hok.2.2.1) f

/-- **`𝒵^P_□ = a₀²Z_□G'_□Q'^*χ` at corresponding cubes** (`χ` the indicator `inC`), for `R_d + 2P ≤ ρ_B`. -/
theorem gwZP_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (hq₁ : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q) (hq₂ : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q))
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    gwZP G.hme G.heM' G.hD' hq₂ U' (G.τ.transportL G.X f) = G.τ.transportL G.X (gwZP G.hme G.heM G.hD hq₁ U f) := by
  -- `χf` lies in `□̃⁰`
  have hsupp : ∀ x, hmulL (inC G.hM G.hR (q := q)) f x ≠ 0 →
      ∀ i, |(x i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun x hx => G.enl0_near hq (by
    by_contra hn
    apply hx
    show ((inC G.hM G.hR (q := q) x : ℝ) : ℂ) • f x = (0 : Matrix (Fin N) (Fin N) ℂ)
    unfold inC
    rw [if_neg fun h => hn (by
      show dist (G.T.ef x) (cubeC G.hM G.hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM G.T q.1
      norm_num
      exact h)]
    simp)
  show Zop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) U'
      (Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) U'
        (Qsd G.T' U' (hmulL (inC G.hM' G.hR' (q := G.cm q)) (G.τ.transportL G.X f)))) =
    G.τ.transportL G.X (Zop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq₁) U
      (Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq₁) U
        (Qsd G.T U (hmulL (inC G.hM G.hR (q := q)) f))))
  rw [G.inC_transport hq, G.Qsd_transport hq _ hsupp]
  exact G.ZG_transport hq hρd _

/-- **`𝒵^U_□ = a₀²Z_□G'_□𝒢_□` at corresponding cubes**, for `R_d + 2P ≤ ρ_B`. -/
theorem gwZU_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (hq₁ : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q) (hq₂ : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q))
    (u : Form1 N (SequenceAverages.N0 G.T)) :
    gwZU G.hme G.heM' G.hD' hG hq₂ U' (G.τ.transportF1 G.X u) =
      G.τ.transportL G.X (gwZU G.hme G.heM G.hD hG hq₁ U u) := by
  show Zop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) U'
      (Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) U'
        (gwG hG G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (G.τ.transportF1 G.X u))) =
    G.τ.transportL G.X (Zop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq₁) U
      (Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq₁) U (gwG hG G.hM G.hR G.hme G.heM G.hD U q u)))
  rw [G.gwG_transport hG hq hρd u]
  exact G.ZG_transport hq hρd _

/-- The sites of `□̃¹` lie within `2L^{m_w+n}` of the centre site of a cube with `CubeOK`. -/
lemma enl1_near {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ enl q 1) :
    ∀ i, |(x i - ciSite q i).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
  have hlev : ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl
  have := abs_vma_enl q hx i
  rw [hlev] at this
  push_cast at this ⊢
  linarith

/-- **`Q'^*R` commutes with the transport on `X`** on the functions which vanish outside the distance `2L^{m_w+n}` of
the centre of a cube with `CubeOK` (`Qsd_transport` at the double radius; the sites within `3P` lie within `R_d`). -/
theorem Qsd_transport2 [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ x, g x ≠ 0 → ∀ i, |(x i - ciSite q i).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) :
    Qsd G.T' U' (G.τ.transportL G.X g) = G.τ.transportL G.X (Qsd G.T U g) := by
  have h5 := G.P5_le_Rd hq
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hqn := hq.2.2.1
  have h3 := G.hρB3 _ hqn
  have hρB := G.hρB _ hqn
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
  have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
  have hnearX : ∀ z : Site (SequenceAverages.N0 G.T), (∀ i, |(z i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ)) →
      z ∈ G.X := fun z hz => by
    have := (G.box_of_near hq hz 0 fun i => by simp only [Pi.zero_apply, abs_zero]; exact hR0).1
    rwa [ofs_zero] at this
  -- the half block side at the scales up to `q + 1` is at most `P`
  have hhalf : ∀ {T0 : SeqDom} {s : ℕ}, T0.L = G.S.L → s ≤ (q.1 : ℕ) + 1 →
      (half T0.L s : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    intro T0 s hT0 hs
    rw [hT0]
    have hodd := two_half_add_one G.S.L_odd s
    have hm4 := G.hmw4
    have hLn : G.S.L ^ s ≤ G.S.L ^ (G.mw + (q.1 : ℕ)) := Nat.pow_le_pow_right G.S.Lpos (by omega)
    exact_mod_cast (show half G.S.L s ≤ G.S.L ^ (G.mw + (q.1 : ℕ)) by omega)
  funext y'
  by_cases hy : ∃ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - ciSite q i).valMinAbs| ≤ 3 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) ∧ G.τ.map z = y'
  · obtain ⟨z, hz, rfl⟩ := hy
    have hzR : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ) := fun i => (hz i).trans (by omega)
    have hzX := hnearX z hzR
    rw [G.τ.transportL_map_mem _ hzX hzX]
    exact G.Qsd_near hq g hzR
  · -- off the images of the sites within `2P` both sides vanish
    have hL0 : Qsd G.T' U' (G.τ.transportL G.X g) y' = 0 := by
      rw [Qsd_apply]
      by_contra hne
      have hJ : G.τ.transportL G.X g (bc G.T'.toDomSeq y') ≠ 0 := fun h0 => hne (by rw [h0]; simp [Ad])
      have hex : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = bc G.T'.toDomSeq y' := by
        by_contra hn
        exact hJ (G.τ.transportL_nmem g hn)
      obtain ⟨x, ⟨hxX, -⟩, hxb⟩ := hex
      have hgx : g x ≠ 0 := by rwa [← hxb, G.τ.transportL_map_mem g hxX hxX] at hJ
      have hx1 := hg x hgx
      -- the scale of `y'` is that of `x`, at most `q + 1`
      have hsc : G.T'.toDomSeq.sc y' ≤ (q.1 : ℕ) + 1 := by
        rw [← sc_bc G.T'.toDomSeq y', ← hxb, G.sc_X hxX]
        exact G.sc_near_le hq fun i => (hx1 i).trans (by omega)
      have hodd' : 2 * half G.T'.L (G.T'.toDomSeq.sc y') + 1 = G.T'.L ^ (G.T'.toDomSeq.sc y') :=
        two_half_add_one G.T'.L_odd _
      have hh' : (half G.T'.L (G.T'.toDomSeq.sc y') : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
        exact hhalf (T0 := G.T') (show G.S'.L = G.S.L from G.hL) hsc
      have hhN : 2 * (half G.T'.L (G.T'.toDomSeq.sc y') : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by omega
      have hw : ∀ i, |(-(bc G.T'.toDomSeq y' i - y' i).valMinAbs)| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
        rw [abs_neg]
        exact (abs_vma_cen_sub G.T'.L _ hodd' hhN y' i).trans hh'
      have hxw := G.near_ofs q hx1 (v := (fun i => -(bc G.T'.toDomSeq y' i - y' i).valMinAbs) ∘ G.τ.σ) (fun i => hw _) (by omega)
      have hxwX := hnearX _ fun i => (hxw i).trans (by omega)
      have hs : ∀ i, 2 * |(-(bc G.T'.toDomSeq y' i - y' i).valMinAbs)| < (SequenceAverages.N0 G.T : ℤ) :=
        fun i => by have := hw i; omega
      have hs' : ∀ i, 2 * |(-(bc G.T'.toDomSeq y' i - y' i).valMinAbs)| < (SequenceAverages.N0 G.T' : ℤ) :=
        fun i => by have := hw i; omega
      refine hy ⟨_, fun i => (hxw i).trans (by omega), ?_⟩
      rw [G.τ.map_ofs hxX hxwX (fun i => hs _) (fun i => hs' _), hxb, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id]
      exact (ofs_neg_vma _ y').symm
    rw [hL0]
    by_cases hy' : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y'
    · obtain ⟨z, ⟨hzX, -⟩, rfl⟩ := hy'
      rw [G.τ.transportL_map_mem _ hzX hzX, Qsd_apply]
      by_contra hne
      have hgb : g (bc G.T.toDomSeq z) ≠ 0 := fun h0 => hne (by rw [h0]; simp [Ad])
      have hb1 := hg _ hgb
      obtain ⟨-, hbz⟩ := G.bc_ofs z
      have hscb : G.T.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 := by
        rw [← sc_bc G.T.toDomSeq z]
        exact G.sc_near_le hq fun i => (hb1 i).trans (by omega)
      have hw : ∀ i, |(-(bc G.T.toDomSeq z i - z i).valMinAbs)| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) :=
        fun i => by rw [abs_neg]; exact (hbz i).trans (hhalf (T0 := G.S) rfl hscb)
      have h2 := G.near_ofs q hb1 hw (by omega)
      rw [← ofs_neg_vma] at h2
      exact hy ⟨z, fun i => (h2 i).trans (by omega), rfl⟩
    · rw [G.τ.transportL_nmem _ hy']

/-- **`𝒬¹_□ = Q'^*Eχ_□C_□χ` under the transport on `X`.** -/
theorem gwQ1E_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    gwQ1E G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (gwQ1E G.hme G.heM G.hD hG U q f) := by
  -- `Eχ_□C_□χf` lies in `□̃¹`, where `χ_□ ≠ 0`
  have hsupp : ∀ x, gwQ1EA G.hme G.heM G.hD hG U q f x ≠ 0 →
      ∀ i, |(x i - ciSite q i).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun x hx => by
    have h1 := corner_supp hG _ hx
    refine G.enl1_near hq ?_
    by_contra hn
    apply h1
    show ((chiC G.hM G.hR (q := q) x : ℝ) : ℂ) • blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q
      (hmulL (inC G.hM G.hR (q := q)) f) x = (0 : Matrix (Fin N) (Fin N) ℂ)
    unfold chiC
    rw [if_neg fun h => hn (by
      show dist (G.T.ef x) (cubeC G.hM G.hR (q := q)) ≤ (((1 : ℕ) : ℝ) + 1) * sM G.T q.1
      push_cast
      linarith)]
    simp
  show Qsd G.T' U' (gwQ1EA G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X f)) =
    G.τ.transportL G.X (Qsd G.T U (gwQ1EA G.hme G.heM G.hD hG U q f))
  rw [G.gwQ1EA_transport hG hq f, G.Qsd_transport2 hq _ hsupp]

/-- **`𝒵^ρ_□ = a₀²Z_□G'_□𝒬¹_□` at corresponding cubes**, for `R_d + 2P ≤ ρ_B`. -/
theorem gwZR_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (hq₁ : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q) (hq₂ : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q))
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    gwZR G.hme G.heM' G.hD' hG hq₂ U' (G.τ.transportL G.X f) = G.τ.transportL G.X (gwZR G.hme G.heM G.hD hG hq₁ U f) := by
  show Zop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) U'
      (Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) U'
        (gwQ1E G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X f))) =
    G.τ.transportL G.X (Zop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq₁) U
      (Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq₁) U (gwQ1E G.hme G.heM G.hD hG U q f)))
  rw [G.gwQ1E_transport hG hq f]
  exact G.ZG_transport hq hρd _

/-- **`𝒵^{ρ'}_□ = a₀²Z_□G'_□G'_□𝒬¹_□` at corresponding cubes**, for `R_d + 2P ≤ ρ_B`. -/
theorem gwZR2_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (hq₁ : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q) (hq₂ : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q))
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    gwZR2 G.hme G.heM' G.hD' hG hq₂ U' (G.τ.transportL G.X f) =
      G.τ.transportL G.X (gwZR2 G.hme G.heM G.hD hG hq₁ U f) := by
  show Zop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) U'
      (Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) U'
        (Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) U'
          (gwQ1E G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X f)))) =
    G.τ.transportL G.X (Zop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq₁) U
      (Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq₁) U
        (Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq₁) U (gwQ1E G.hme G.heM G.hD hG U q f))))
  rw [G.gwQ1E_transport hG hq f]
  exact G.ZGG_transport hq hρd _

/-- **`G_□h_□` at corresponding cubes**, for `R_d + 2P ≤ ρ_B`. -/
theorem GHL_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR}
    (hq : G.CubeOK U U' q) (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (u : Form1 N (SequenceAverages.N0 G.T)) :
    vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (G.τ.transportF1 G.X u)) =
      G.τ.transportF1 G.X (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q (HL (hWDir _ G.hM G.hR G.hD q) u)) := by
  set Ω := ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) with hΩdef
  have hΩsub : ∀ z, hWDir _ G.hM G.hR G.hD q z ≠ 0 → z ∈ Ω := fun z hz =>
    enl_zero_subset_ballC G.hme G.heM q (G.hjT hq) (hWDir_ne_enl G.hD q hz)
  set w := HL (hWDir _ G.hM G.hR G.hD q) u with hwdef
  have hwΩ : G.τ.transportF1 G.X w = G.τ.transportF1L Ω w := by
    funext ν
    refine (G.τ.transportL_eq_X (w _) fun z hz => ?_).symm
    show ((hWDir _ G.hM G.hR G.hD q z : ℝ) : ℂ) • u _ z = 0
    by_cases h0 : hWDir _ G.hM G.hR G.hD q z = 0
    · rw [h0]; simp
    · exact absurd (hΩsub z h0) hz
  have hGΩ : G.τ.transportF1L Ω (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q w) =
      G.τ.transportF1 G.X (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q w) := by
    funext ν
    exact G.τ.transportL_eq_X _ fun z hz => G.vectorCubeGreen_supp hG hq w _ hz
  rw [G.HL_transport hq, hwΩ, ← G.vectorCubeGreen_transport hG hq hρd w, hGΩ]

/-- `h_□` times a form vanishes off `□̃⁰`. -/
lemma HL_supp_enl {q : Cube G.T G.hM G.hR} (B : Form1 N (SequenceAverages.N0 G.T)) :
    ∀ μ x, HL (hWDir _ G.hM G.hR G.hD q) B μ x ≠ 0 → x ∈ enl q 0 := fun μ x hx =>
  hWDir_ne_enl G.hD q fun h0 => hx (by
    show ((hWDir _ G.hM G.hR G.hD q x : ℝ) : ℂ) • B μ x = 0
    rw [h0]; simp)

/-- **`h_□` after an operator which is transported pointwise on `□̃⁰`.** -/
lemma HL_transport_pt {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (B : Form1 N (SequenceAverages.N0 G.T))
    (B' : Form1 N (SequenceAverages.N0 G.T'))
    (hB : ∀ x ∈ enl q 0, ∀ μ, B' (G.τ.σ μ) (G.τ.map x) = B μ x) :
    HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) B' = G.τ.transportF1 G.X (HL (hWDir _ G.hM G.hR G.hD q) B) := by
  obtain ⟨hs, hs'⟩ := G.hsuppX hq
  funext ν'
  obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
  rw [GridMap.transportF1_apply]
  exact mul_transport' G.τ _ _ (fun z hz => ⟨hs z hz, hs z hz⟩) hs' (fun z hz h1 => G.hmapH hq z hz h1)
    (B ν) (B' (G.τ.σ ν)) fun z _ hz => hB z (hWDir_ne_enl G.hD q hz) ν

/-- **`K(h_□)G_□h_□` at corresponding cubes**, `K(h) = [h, Δ(𝐔) + DD^* + Q^*𝖺Q]`, for `R_d + 2P ≤ ρ_B`. -/
theorem gwK_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR}
    (hq : G.CubeOK U U' q) (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (u : Form1 N (SequenceAverages.N0 G.T)) :
    gwK hG G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (G.τ.transportF1 G.X u) =
      G.τ.transportF1 G.X (gwK hG G.hM G.hR G.hme G.heM G.hD U q u) := by
  set V := vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q (HL (hWDir _ G.hM G.hR G.hD q) u) with hVdef
  show HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (Asop G.T' hG U' (vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U'
        (G.cm q) (HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (G.τ.transportF1 G.X u)))) -
      Asop G.T' hG U' (HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U'
        (G.cm q) (HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (G.τ.transportF1 G.X u)))) =
    G.τ.transportF1 G.X (HL (hWDir _ G.hM G.hR G.hD q) (Asop G.T hG U V) -
      Asop G.T hG U (HL (hWDir _ G.hM G.hR G.hD q) V))
  rw [G.GHL_transport hG hq hρd u, G.transportF1_sub]
  refine congrArg₂ (· - ·) (G.HL_transport_pt hq _ _ fun x hx μ => G.Asop_pt hG hq V hx μ) ?_
  rw [G.HL_transport hq]
  exact G.Asop_transport hG hq _ (G.HL_supp_enl _)

/-- **`D_𝐔` of a function carried by the ball of a cube with `CubeOK`**: `D_𝐔` of its transport on the ball is the
transport on `X` of `D_𝐔`. -/
lemma D0_ball_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1) (a : ℂ)
    (h : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    (hh : ∀ z, z ∉ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) → h z = 0) :
    D0 a U' (G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) h) =
      G.τ.transportF1 G.X (D0 a U h) := by
  obtain ⟨hΩX, -, -⟩ := G.ball_map hq (G.hjT hq)
  set Ω := ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) with hΩdef
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have hP12 := G.P_ge_12 q.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hRd0 : (0 : ℤ) ≤ (G.Rd q.1 : ℤ) := by positivity
  funext μ' y'
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  set e : Fin 4 → ℤ := Pi.single μ (1 : ℤ) with hedef
  have hw : ∀ i, |e i| ≤ 1 := fun i => abs_single_le_one μ i (c := 1) (by simp)
  have hw' : ∀ i, |(-e) i| ≤ 1 := fun i => by rw [Pi.neg_apply, abs_neg]; exact hw i
  -- the boxes of the radius `1` about the sites of the ball
  have hbox : ∀ z ∈ Ω, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) → ofs z w ∈ G.X ∧
      G.τ.CorrAt U U' (ofs z w) := fun z hz =>
    G.box_gen hq (G.ball_facts hq hz).2.2.2.1 (by omega)
  have hmo : ∀ z ∈ G.X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) → ofs z w ∈ G.X →
      G.τ.map (ofs z w) = ofs (G.τ.map z) (w ∘ G.τ.σ.symm) := fun z hz w hw1 hzw =>
    G.τ.map_ofs hz hzw (fun i => by have := hw1 i; omega) (fun i => by have := hw1 i; omega)
  -- a nonzero value of the transport at a forward neighbour comes from a site of the ball
  have hfw : ∀ y : Site (SequenceAverages.N0 G.T'), G.τ.transportL Ω h (ofs y (e ∘ G.τ.σ.symm)) ≠ 0 →
      ∃ z ∈ Ω, ofs z (-e) ∈ G.X ∧ G.τ.map (ofs z (-e)) = y := by
    intro y hy
    by_contra hn
    apply hy
    refine G.τ.transportL_nmem _ ?_
    rintro ⟨z, ⟨hzΩ, hzX⟩, hzy⟩
    refine hn ⟨z, hzΩ, (hbox z hzΩ _ hw').1, ?_⟩
    rw [hmo z hzX _ hw' (hbox z hzΩ _ hw').1, hzy]
    exact ofs_ofs_neg' _ _
  rw [GridMap.transportF1_apply]
  show a⁻¹ • (Ad (U' (G.τ.σ μ) y') (G.τ.transportL Ω h (y' + unit _ (G.τ.σ μ))) - G.τ.transportL Ω h y') =
    G.τ.transportL G.X (D0 a U h μ) y'
  rw [add_unit_eq_ofs, show (Pi.single (G.τ.σ μ) (1 : ℤ) : Fin 4 → ℤ) = e ∘ G.τ.σ.symm from
    (single_comp_symm G.τ.σ μ 1).symm]
  by_cases hy : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y'
  · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hy
    rw [G.τ.transportL_map_mem _ hxX hxX]
    show _ = a⁻¹ • (Ad (U μ x) (h (x + unit _ μ)) - h x)
    rw [add_unit_eq_ofs]
    by_cases hc : x ∈ Ω ∨ ofs x e ∈ Ω
    · -- near the ball the configurations agree at `x` and `τ` carries the step
      have hxe : ofs x e ∈ G.X ∧ U' (G.τ.σ μ) (G.τ.map x) = U μ x := by
        rcases hc with hc | hc
        · refine ⟨(hbox x hc e hw).1, ?_⟩
          have h0 := (hbox x hc 0 (fun i => by simp)).2.1 μ
          rwa [ofs_zero] at h0
        · refine ⟨hΩX hc, ?_⟩
          have h0 := (hbox _ hc (-e) hw').2.1 μ
          rwa [ofs_ofs_neg'] at h0
      rw [hxe.2, ← hmo x hxX e hw hxe.1]
      have h1 : G.τ.transportL Ω h (G.τ.map (ofs x e)) = h (ofs x e) := by
        by_cases hm : ofs x e ∈ Ω
        · exact G.τ.transportL_map_mem _ hxe.1 hm
        · rw [G.τ.transportL_map_nmem _ hxe.1 hm, hh _ hm]
      have h2 : G.τ.transportL Ω h (G.τ.map x) = h x := by
        by_cases hm : x ∈ Ω
        · exact G.τ.transportL_map_mem _ hxX hm
        · rw [G.τ.transportL_map_nmem _ hxX hm, hh _ hm]
      rw [h1, h2]
    · push Not at hc
      rw [hh _ hc.1, hh _ hc.2, G.τ.transportL_map_nmem _ hxX hc.1]
      have h1 : G.τ.transportL Ω h (ofs (G.τ.map x) (e ∘ G.τ.σ.symm)) = 0 := by
        by_contra hne
        obtain ⟨z, hzΩ, hzX', hzx⟩ := hfw _ hne
        apply hc.2
        rw [← G.τ.injOn hzX' hxX hzx, ofs_ofs, neg_add_cancel, ofs_zero]
        exact hzΩ
      rw [h1]
      simp [Ad]
  · rw [G.τ.transportL_nmem _ hy, G.τ.transportL_nmem (Y := Ω) h (y := y') fun ⟨x, ⟨_, hxX⟩, hxy⟩ =>
      hy ⟨x, ⟨hxX, hxX⟩, hxy⟩]
    have h1 : G.τ.transportL Ω h (ofs y' (e ∘ G.τ.σ.symm)) = 0 := by
      by_contra hne
      obtain ⟨z, -, hzX', hzx⟩ := hfw _ hne
      exact hy ⟨_, ⟨hzX', hzX'⟩, hzx⟩
    rw [h1]
    simp [Ad]

/-- **`P_D` depends on its argument through `π_Ω`.** -/
lemma PsD_P0 [NeZero N] (S : SeqDom) {GG : GaugeGroup N} (hG : GG.LieInput)
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (SequenceAverages.N0 S)) (aa : ℝ) (Ω : Set (Site (SequenceAverages.N0 S)))
    (g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    SFBounds.PsD S hG inN log U aa Ω g = SFBounds.PsD S hG inN log U aa Ω (SequenceOperators.piF0 hG Ω g) := by
  show Xop (SFBounds.piB S hG Ω) (cinv (SequenceOperators.piF0 hG Ω) (SequenceOperators.DeltaP S inN log U aa))
      (SequenceOperators.Qpseq S inN log U) (SequenceOperators.QpseqStar S inN log U) g =
    Xop (SFBounds.piB S hG Ω) (cinv (SequenceOperators.piF0 hG Ω) (SequenceOperators.DeltaP S inN log U aa))
      (SequenceOperators.Qpseq S inN log U) (SequenceOperators.QpseqStar S inN log U) (SequenceOperators.piF0 hG Ω g)
  rw [Xop_apply, Xop_apply, cinv_P (SequenceOperators.piF0_idem hG Ω)]

/-- **`P_D` takes its values in `Ω`.** -/
lemma PsD_supp [NeZero N] (S : SeqDom) {GG : GaugeGroup N} (hG : GG.LieInput)
    (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop) (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (SequenceAverages.N0 S)) (aa : ℝ) (Ω : Set (Site (SequenceAverages.N0 S)))
    (g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) {z : Site (SequenceAverages.N0 S)} (hz : z ∉ Ω) :
    SFBounds.PsD S hG inN log U aa Ω g z = 0 := by
  unfold SFBounds.PsD
  rw [Xop_apply]
  exact Gp_supp S hG inN log U aa Ω _ hz

/-- **`P_D` of the local sequences of a cube with `CubeOK` under the transport on its ball**:
`J_Ω P_D(□) = P_D(τ□) J_Ω`, from `Xop_transport_gen` as `RsD_transport`. -/
theorem PsD_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0))
      (SFBounds.PsD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
        (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) g) =
    SFBounds.PsD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1
        (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0))
      (G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) g) := by
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  obtain ⟨hfac, hRN, hRN', hGp⟩ := G.loc_ingr hG hq
  have hBD := fun y (hy : y ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) =>
    G.inBD_iff hq hy
  obtain ⟨hsurj, hinj⟩ := PBs_surj_inj hG G.τ (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) hΩX hΩmap hΩ' hBD
  have e : ∀ {S : SeqDom} (Ω₀ : Set (Site (SequenceAverages.N0 S))) (U₀ : Config N (SequenceAverages.N0 S))
      (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ),
      SFBounds.PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀ 1 Ω₀ f =
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀ 1 Ω₀ ∘ₗ
          Qsd S U₀ ∘ₗ cinv (PBs S hG Ω₀) (Qd S U₀ ∘ₗ SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀ 1 Ω₀ ∘ₗ SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀ 1 Ω₀ ∘ₗ Qsd S U₀) ∘ₗ Qd S U₀ ∘ₗ
          SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀ 1 Ω₀) f :=
    fun Ω₀ U₀ f => by
      unfold SFBounds.PsD
      rw [Xop_site]
  set Ω := ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) with hΩdef
  set Ω' := ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0) with hΩ'def
  refine (congrArg (G.τ.transportL Ω) (e (S := (G.DL q (G.hjT hq)).toSeqDom) Ω U g)).trans (Eq.trans ?_
    (e (S := (G.DL' q (G.hjT' hq)).toSeqDom) Ω' U' (G.τ.transportL Ω g)).symm)
  exact Xop_transport_gen (G.τ.transportL Ω) (PB := PBs (G.DL q (G.hjT hq)).toSeqDom hG Ω)
    (Gp := SequenceOperators.Gp (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω)
    (Qs := Qsd (G.DL q (G.hjT hq)).toSeqDom U) (Q := Qd (G.DL q (G.hjT hq)).toSeqDom U)
    (PB' := PBs (G.DL' q (G.hjT' hq)).toSeqDom hG Ω')
    (Gp' := SequenceOperators.Gp (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1 Ω')
    (Qs' := Qsd (G.DL' q (G.hjT' hq)).toSeqDom U') (Q' := Qd (G.DL' q (G.hjT' hq)).toSeqDom U')
    (PBs_idem (G.DL q (G.hjT hq)).toSeqDom hG Ω) (PBs_idem (G.DL' q (G.hjT' hq)).toSeqDom hG Ω')
    (PBs_transport hG G.τ (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) hΩX hΩmap hΩ' hBD) hGp
    (fun g' => PBQd_transport hG G.τ G.hk G.hL (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) U U' hΩX hΩmap hΩ' hBD
      (G.R q.1) hfac hRN hRN' _ fun z hz => Gp_supp (G.DL q (G.hjT hq)).toSeqDom hG _ _ U 1 Ω g' hz)
    (fun v hv => Qsd_transport_PB hG G.τ G.hk G.hL (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) U U' hΩX hΩmap hΩ'
      hBD (G.R q.1) hfac hRN hRN' v hv) hsurj hinj g

/-- **`D_𝐔P_□D^*_𝐔` at corresponding cubes** (the projection term of the local sequences), for `R_d + 2P ≤ ρ_B`. -/
theorem gwQ_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1) (B : Form1 N (SequenceAverages.N0 G.T)) :
    gwQ hG G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (G.τ.transportF1 G.X B) =
      G.τ.transportF1 G.X (gwQ hG G.hM G.hR G.hme G.heM G.hD U q B) := by
  obtain ⟨hd1, -, hd3, -⟩ := G.dir_op_eq hq
  have eQ : gwQ hG G.hM G.hR G.hme G.heM G.hD U q =
      vectorDirichletDP hG (G.DL q (G.hjT hq)).toSeqDom U
        (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) := by
    unfold gwQ
    refine (dite_eq_left_of_eq_true (eq_true hq.1)).trans ?_
    exact congrArg (vectorDirichletDP hG (G.DL q (G.hjT hq)).toSeqDom U) hd1
  have eQ' : gwQ hG G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) =
      vectorDirichletDP hG (G.DL' q (G.hjT' hq)).toSeqDom U'
        (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)) := by
    unfold gwQ
    refine (dite_eq_left_of_eq_true (eq_true hq.2.1)).trans ?_
    exact congrArg (vectorDirichletDP hG (G.DL' q (G.hjT' hq)).toSeqDom U') hd3
  rw [eQ, eQ']
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  set Ω := ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) with hΩdef
  set Ω' := ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0) with hΩ'def
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have hP12 := G.P_ge_12 q.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hRd0 : (0 : ℤ) ≤ (G.Rd q.1 : ℤ) := by positivity
  have ha0 : ((SequenceAverages.a0 (G.DL' q (G.hjT' hq)).toSeqDom : ℝ) : ℂ) =
      ((SequenceAverages.a0 (G.DL q (G.hjT hq)).toSeqDom : ℝ) : ℂ) := G.a0_eq
  set a : ℂ := ((SequenceAverages.a0 (G.DL q (G.hjT hq)).toSeqDom : ℝ) : ℂ) with hadef
  show D0 ((SequenceAverages.a0 (G.DL' q (G.hjT' hq)).toSeqDom : ℝ) : ℂ) U'
      (SFBounds.PsD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        U' 1 Ω' (Ds1 ((SequenceAverages.a0 (G.DL' q (G.hjT' hq)).toSeqDom : ℝ) : ℂ) U' (G.τ.transportF1 G.X B))) =
    G.τ.transportF1 G.X (D0 a U (SFBounds.PsD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω (Ds1 a U B)))
  rw [ha0]
  -- `D^*` at the sites of the ball
  have hDs : ∀ z ∈ Ω, Ds1 a U' (G.τ.transportF1 G.X B) (G.τ.map z) = Ds1 a U B z := fun z hz => by
    obtain ⟨hzX, -, -, hzc, -⟩ := G.ball_facts hq hz
    have hbz := G.box_gen hq hzc (r := ((2 : ℕ) : ℤ)) (by omega)
    refine Ds1_agreeP a (G.τ.agreeP_of_box hzX hbz (by omega) (by omega)) fun w hw ρ => ?_
    have hw2 : ∀ i, |w i| ≤ ((2 : ℕ) : ℤ) := fun i => (hw i).trans (by norm_num)
    rw [← G.τ.map_ofs hzX (hbz w hw2).1 (fun i => by have := hw2 i; omega) (fun i => by have := hw2 i; omega),
      GridMap.transportF1_apply]
    exact G.τ.transportL_map_mem (B ρ) (hbz w hw2).1 (hbz w hw2).1
  have hP0 : SequenceOperators.piF0 hG Ω' (Ds1 a U' (G.τ.transportF1 G.X B)) =
      G.τ.transportL Ω (SequenceOperators.piF0 hG Ω (Ds1 a U B)) := by
    funext y
    show Ω'.indicator (fun x => piProj hG (Ds1 a U' (G.τ.transportF1 G.X B) x)) y =
      G.τ.transportL Ω (Ω.indicator (fun x => piProj hG (Ds1 a U B x))) y
    by_cases hy : y ∈ Ω'
    · obtain ⟨z, hz, rfl⟩ := hΩ' y hy
      rw [Set.indicator_of_mem hy, G.τ.transportL_map_mem _ (hΩX hz) hz, Set.indicator_of_mem hz, hDs z hz]
    · rw [Set.indicator_of_notMem hy, G.τ.transportL_nmem _ fun ⟨z, ⟨hzΩ, _⟩, hzy⟩ => hy (hzy ▸ hΩmap z hzΩ)]
  have hPs : SFBounds.PsD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1 Ω' (Ds1 a U' (G.τ.transportF1 G.X B)) =
      G.τ.transportL Ω (SFBounds.PsD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω (Ds1 a U B)) :=
    (PsD_P0 (G.DL' q (G.hjT' hq)).toSeqDom hG _ _ U' 1 Ω' _).trans
      ((congrArg (SFBounds.PsD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1 Ω') hP0).trans
      ((G.PsD_transport hG hq _).symm.trans (congrArg (G.τ.transportL Ω)
        (PsD_P0 (G.DL q (G.hjT hq)).toSeqDom hG _ _ U 1 Ω _).symm)))
  rw [hPs]
  exact G.D0_ball_transport hq hρd a (SFBounds.PsD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
    (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω (Ds1 a U B))
    fun z hz => PsD_supp (G.DL q (G.hjT hq)).toSeqDom hG _ _ U 1 Ω _ hz

/-- **`P_{□,1}(h_□)G_□h_□` at corresponding cubes**, `P_{□,1}(h) = [D_𝐔P_□D^*_𝐔, h]`, for `R_d + 2P ≤ ρ_B`. -/
theorem gwC_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR}
    (hq : G.CubeOK U U' q) (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (u : Form1 N (SequenceAverages.N0 G.T)) :
    gwC hG G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (G.τ.transportF1 G.X u) =
      G.τ.transportF1 G.X (gwC hG G.hM G.hR G.hme G.heM G.hD U q u) := by
  set V := vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q (HL (hWDir _ G.hM G.hR G.hD q) u) with hVdef
  show gwQ hG G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q))
        (vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
          (HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (G.τ.transportF1 G.X u)))) -
      HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (gwQ hG G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q)
        (vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
          (HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (G.τ.transportF1 G.X u)))) =
    G.τ.transportF1 G.X (gwQ hG G.hM G.hR G.hme G.heM G.hD U q (HL (hWDir _ G.hM G.hR G.hD q) V) -
      HL (hWDir _ G.hM G.hR G.hD q) (gwQ hG G.hM G.hR G.hme G.heM G.hD U q V))
  rw [G.GHL_transport hG hq hρd u, G.HL_transport hq, G.gwQ_transport hG hq hρd, G.gwQ_transport hG hq hρd,
    G.HL_transport hq, G.transportF1_sub]

end WGrid

end GridMaps
end CoreLean
