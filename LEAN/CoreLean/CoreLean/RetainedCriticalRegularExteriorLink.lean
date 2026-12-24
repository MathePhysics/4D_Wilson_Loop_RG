module

public import CoreLean.RetainedCriticalRegularInnerLinks
public import CoreLean.RetainedInteriorAverages

@[expose] public section

/-! The sharper prescribed-data link bound in the penultimate observation layer. -/
namespace CoreLean.RetainedVariational

open Lattices LatticePaths LatticeKappa RelativeAverage RetainedGauge RetainedInteriorStraddling
  RetainedAxialSmallness RetainedCloseTransports AxialReference BlockPaths SeqDom SequenceAverages SequenceIndex
  MultiscaleAverages LevelsBridge AxialStraightLattice BoxGeometry Metric RetainedInteriorParentChain RetainedInteriorAverages RetainedInteriorAveragesStep
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

private theorem exterior_reduce_child (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) {n : ℕ}
    (hn : n < T.k) (y : Level[T, n + 1]) (v : Fin 4 → ℤ) :
    let red := criticalRegularSequenceReduction S T hL hk hm
    red n (ofs (up (hS T) T.mT T.k n y) v) = ofs (up (hS S) S.mT S.k n (red (n + 1) y)) v := by
  intro red
  have h := critical_regular_periodReduction_ofs
    (critical_regular_sequence_period_dvd S T hL hk hm n) (up (hS T) T.mT T.k n y) v
  exact h.trans (congrArg (fun x => ofs x v) (critical_regular_sequence_reduction_up S T hL hk hm n hn y))

/-- Period reduction commutes with taking the parent of an actual fine site. -/
theorem critical_regular_reduction_parent (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) {n : ℕ}
    (hn : n < T.k) (x : Level[T, n]) :
    let red := criticalRegularSequenceReduction S T hL hk hm
    red (n + 1) (parent T n x) = parent S n (red n x) := by
  intro red
  obtain ⟨v, hv, hx⟩ := parent_offset T hn x
  let y := red (n + 1) (parent T n x)
  have hnS : n < S.k := hn.trans_eq hk.symm
  have hST : hS S = hS T := by simp only [hS, hL]
  have hv' : InM (hS S) v := hST.symm ▸ hv
  have hProj : red n x = ofs (up (hS S) S.mT S.k n y) v :=
    (congrArg (red n) hx).trans (exterior_reduce_child S T hL hk hm hn (parent T n x) v)
  exact (parent_of_child S hnS y v hv').symm.trans (congrArg (parent S n) hProj.symm)

/-- The projection of a whole parent block stays within half a parent
spacing of the reduced parent centre. -/
theorem critical_regular_projected_child_distance (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) {n : ℕ}
    (hn : n < T.k) (y : Level[T, n + 1]) :
    let red := criticalRegularSequenceReduction S T hL hk hm
    ∀ x ∈ block (up (hS T) T.mT T.k n y) (hS T),
      dist (levelPoint S n (red n x)) (levelPoint S (n + 1) (red (n + 1) y)) ≤
        sp S.L S.k (n + 1) / 2 := by
  intro red x hx
  obtain ⟨v, hv, rfl⟩ := hx
  have hRed : red n (ofs (up (hS T) T.mT T.k n y) v) =
      ofs (up (hS S) S.mT S.k n (red (n + 1) y)) v := exterior_reduce_child S T hL hk hm hn y v
  rw [hRed]
  have hnS : n < S.k := hn.trans_eq hk.symm
  have hST : hS S = hS T := by simp only [hS, hL]
  have h := child_mem_parent_cell S hnS (red (n + 1) y) v (hST.symm ▸ hv)
  simpa only [Δ, mem_cell, dist_eq_norm] using h

/-- The integer top cell selected in the covering lattice gives the
actual parent on the auxiliary torus at the penultimate level. -/
theorem critical_regular_cover_parent_from_block (T : SeqDom) {n : ℕ} (hn : n < T.k)
    (u b : CoverSite)
    (hBlk : Blk (Lz (hS T)) (n + 1) ((Lz (hS T)) ^ (n + 1) • b) ((Lz (hS T)) ^ n • u)) :
    parent T n (reduceCover (nn (hS T) T.mT T.k n) u) = reduceCover (nn (hS T) T.mT T.k (n + 1)) b := by
  let L := Lz (hS T)
  let m := L ^ n
  let v : CoverSite := fun μ => u μ - L * b μ
  have hm : 0 < m := pow_pos (Lz_pos _) _
  have hL : L = 2 * (hS T : ℤ) + 1 := rfl
  have hv : InM (hS T) v := by
    intro μ
    have he : (((Lz (hS T)) ^ n • u) μ - ((Lz (hS T)) ^ (n + 1) • b) μ) = m * v μ := by
      change L ^ n * u μ - L ^ (n + 1) * b μ = L ^ n * (u μ - L * b μ)
      rw [pow_succ]
      ring
    obtain ⟨hlo, hhi⟩ := hBlk μ
    rw [he, show (Lz (hS T)) ^ (n + 1) = m * L from pow_succ _ _] at hlo hhi
    rw [hL] at hlo hhi
    change -(hS T : ℤ) ≤ v μ ∧ v μ ≤ (hS T : ℤ)
    constructor
    · by_contra! h
      have h' : v μ ≤ -(hS T : ℤ) - 1 := by omega
      have hb := mul_le_mul_of_nonneg_left h' hm.le
      nlinarith only [hb, hlo, hm]
    · by_contra! h
      have h' : (hS T : ℤ) + 1 ≤ v μ := by omega
      have hb := mul_le_mul_of_nonneg_left h' hm.le
      nlinarith only [hb, hhi, hm]
  let y := reduceCover (nn (hS T) T.mT T.k (n + 1)) b
  have hV : reduceCover (nn (hS T) T.mT T.k n) u = ofs (up (hS T) T.mT T.k n y) v := by
    change reduceCover (nn (hS T) T.mT T.k n) u =
      ofs (up (hS T) T.mT T.k n (fun i => (b i : ZMod (nn (hS T) T.mT T.k (n + 1))))) v
    rw [up_intCast _ _ _ _ hn]
    funext μ
    simp only [reduceCover, ofs, Pi.add_apply]
    have he : u μ = ((2 * hS T + 1 : ℕ) : ℤ) * b μ + v μ := by
      simp only [v, L, Lz, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [he]
    push_cast
    rfl
  exact (congrArg (parent T n) hV).trans (parent_of_child T hn y v hv)

/-- Every reduced child of an exterior parent belongs to the actual
prescribed layer if its enclosing block projects inside the lower domain. -/
theorem critical_regular_exterior_block_projects_to_layer (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) {n : ℕ}
    (hn : n < T.k) (y : Level[T, n + 1]) :
    let red := criticalRegularSequenceReduction S T hL hk hm
    let z := up (hS T) T.mT T.k n y
    levelPoint S (n + 1) (red (n + 1) y) ∉ S.Ω (n + 1) →
    (∀ x ∈ block z (hS T), levelPoint S n (red n x) ∈ S.Ω n) →
    ∀ x ∈ block z (hS T), levelPoint S n (red n x) ∈ S.Γ n := by
  intro red z hy hInside x hx
  have hnS : n < S.k := hn.trans_eq hk.symm
  refine ⟨⟨hInside x hx, levelPoint_mem_lattice S hnS.le (red n x)⟩, ?_⟩
  obtain ⟨d, hd, rfl⟩ := hx
  have hST : hS S = hS T := by simp only [hS, hL]
  have hRed : red n (ofs z d) = ofs (up (hS S) S.mT S.k n (red (n + 1) y)) d := by
    exact exterior_reduce_child S T hL hk hm hn y d
  rw [hRed]
  let z' := up (hS S) S.mT S.k n (red (n + 1) y)
  have hd' : InM (hS S) d := hST.symm ▸ hd
  obtain ⟨p, hp⟩ := (block_coordinates z' (ofs z' d) (hS S)).1 ⟨d, hd', rfl⟩
  rw [hp]
  exact exterior_child S hnS (red (n + 1) y) hy p

/-- With the two parent blocks exterior to the upper domain after
reduction, the actual penultimate link reads only prescribed data. -/
theorem critical_regular_exterior_link_on (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cax : ℝ, 0 < cax ∧
    ∀ (S T : SeqDom), S.L = L →
    ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (U : Cfg[S])
      (w : Fine[T] → Matˣ), (∀ x, w x ∈ G.carrier) →
    ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → (L : ℝ)^2 * ε + δ ≤ cax →
      ∀ (Z : Set (Tor (ellT S.L S.mT))), RegularDataOn S Z (layerData S U) ε → (∀ c, layerData S U c ∈ G.carrier) →
    ∀ n, n < T.k → ∀ (x : Level[T, n]) (i : Fin 4),
      let red := criticalRegularSequenceReduction S T hL hk hm
      let W : Cfg[T] := Config.gauge (fun i x => U i (red 0 x)) w
      let Y := averaged T W n
      let p := parent T n x
      let q := parent T n (x + unit _ i)
      let z := up (hS T) T.mT T.k n p
      let z' := up (hS T) T.mT T.k n q
      levelPoint S (n + 1) (red (n + 1) p) ∉ S.Ω (n + 1) →
      levelPoint S (n + 1) (red (n + 1) q) ∉ S.Ω (n + 1) →
      (∀ x ∈ block z (hS T), levelPoint S n (red n x) ∈ S.Ω n ∩ Z) →
      (∀ x ∈ block z' (hS T), levelPoint S n (red n x) ∈ S.Ω n ∩ Z) →
      (∀ s : Pts (hS T), trans Y z (hS T) s = 1) →
      (∀ s : Pts (hS T), trans Y z' (hS T) s = 1) →
      (q ≠ p → ‖(averaged T W (n + 1) i p : Mat) - 1‖ ≤ δ) →
      ‖(Y i x : Mat) - 1‖ ≤ 59 * Real.sqrt N * ((L : ℝ)^2 * ε) + δ := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨cOne, hcOne, hOne⟩ := critical_regular_inner_same_block G hGc h hh
  obtain ⟨cTwo, hcTwo, hTwo⟩ := critical_regular_inner_links G hGc h hh
  refine ⟨min cOne cTwo, lt_min hcOne hcTwo, ?_⟩
  intro S T hSL hL hk hm U w hw ε δ hε hδ hSmall Z hData hGroup n hn x i
    red W Y p q z z' hp hq hz hz' hAx hAx' hTop
  have hLT : T.L = L := hL.symm.trans hSL
  have hTS : hS T = h := by simp only [hS, hLT, h]
  have hCoeff : ((2 * hS T + 1 : ℕ) : ℝ) = (L : ℝ) := by rw [← L_eq T, hLT]
  rw [← hTS] at hOne hTwo
  have hSize := level_size T hn
  have hZLayer (y : Level[T, n]) (hy : y ∈ block z (hS T)) :
      levelPoint S n (red n y) ∈ S.Γ n ∩ Z :=
    ⟨critical_regular_exterior_block_projects_to_layer S T hL hk hm hn p hp
      (fun y hy => (hz y hy).1) y hy, (hz y hy).2⟩
  by_cases hSame : q = p
  · obtain ⟨d, hd, hd', hdEq⟩ := same_parent_bond_offsets T hn x i hSame
    obtain ⟨hY, hP⟩ := critical_regular_periodic_prescribed_region_on G S T hL hk hm U n hn.le w hw
      hε hData hGroup (block z (hS T)) hZLayer
    have hS₀ : (((2 * hS T + 1 : ℕ) : ℝ)^2) * ε ≤ cOne := by
      rw [hCoeff]
      exact (le_add_of_nonneg_right hδ).trans (hSmall.trans (min_le_left _ _))
    have hB := hOne Y z ε hε hS₀ hY hP hAx d i hd hd'
    rw [hCoeff] at hB
    have hLink : Y i x = Y i (ofs z d) := congrArg (Y i) hdEq
    rw [hLink]
    exact hB.trans (le_add_of_nonneg_right hδ)
  · have hNext : q = p + unit _ i := (parent_neighbour T hn x i).resolve_left hSame
    have hCentre : nextCentre z (hS T) i = z' := by
      dsimp only [z']
      rw [hNext]
      exact SFCov.ofs_up_single _ _ _ _ hn p i
    have hZ'Layer (y : Level[T, n]) (hy : y ∈ block z' (hS T)) :
        levelPoint S n (red n y) ∈ S.Γ n ∩ Z :=
      ⟨critical_regular_exterior_block_projects_to_layer S T hL hk hm hn q hq
        (fun y hy => (hz' y hy).1) y hy, (hz' y hy).2⟩
    have hLayer (y : Level[T, n]) (hy : y ∈ twoBlocks z (hS T) i) :
        levelPoint S n (red n y) ∈ S.Γ n ∩ Z := by
      rcases twoBlocks_endpoints hSize hy with hLeft | hRight
      · exact hZLayer y ⟨rep z (hS T) y, hLeft, (StraightExtension.ofs_rep z (hS T) y).symm⟩
      · have hRoom : 4 * hS T + 2 ≤ nn (hS T) T.mT T.k n := by omega
        have hBm := bp_is_next_bm T hn hRoom p i y hRight
        rw [← hNext] at hBm
        exact hZ'Layer y ⟨rep z' (hS T) y, hBm, (StraightExtension.ofs_rep z' (hS T) y).symm⟩
    obtain ⟨hY, hP⟩ := critical_regular_periodic_prescribed_region_on G S T hL hk hm U n hn.le w hw
      hε hData hGroup (twoBlocks z (hS T) i) hLayer
    have hX : x ∈ block z (hS T) := parent_offset T hn x
    have hX' : x + unit _ i ∈ block z' (hS T) := parent_offset T hn (x + unit _ i)
    have hAvg : avgM Y z i (hS T) = averaged T W (n + 1) i p := by
      symm
      change Mcfg (hS T) T.mT T.k (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) n Y i p = _
      rw [Mcfg_LogM]
    have hTop' : ‖(avgM Y z i (hS T) : Mat) - 1‖ ≤ δ := by rw [hAvg]; exact hTop hSame
    have hS₀ : (((2 * hS T + 1 : ℕ) : ℝ)^2) * ε + δ ≤ cTwo := by
      rw [hCoeff]
      exact hSmall.trans (min_le_right _ _)
    let b : Bond (nn (hS T) T.mT T.k n) := ⟨x, i, true⟩
    have hB := hTwo Y z i ε δ hSize hε hS₀ hY hP hAx (by rwa [hCentre]) hTop' b
      (left_subset _ _ _ hX) (right_subset _ _ _ (hCentre.symm ▸ hX'))
    rw [hCoeff] at hB
    exact hB
theorem critical_regular_exterior_link (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cax : ℝ, 0 < cax ∧
    ∀ (S T : SeqDom), S.L = L →
    ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (U : Cfg[S])
      (w : Fine[T] → Matˣ), (∀ x, w x ∈ G.carrier) →
    ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → (L : ℝ)^2 * ε + δ ≤ cax →
      RegularData S (layerData S U) ε → (∀ c, layerData S U c ∈ G.carrier) →
    ∀ n, n < T.k → ∀ (x : Level[T, n]) (i : Fin 4),
      let red := criticalRegularSequenceReduction S T hL hk hm
      let W : Cfg[T] := Config.gauge (fun i x => U i (red 0 x)) w
      let Y := averaged T W n
      let p := parent T n x
      let q := parent T n (x + unit _ i)
      let z := up (hS T) T.mT T.k n p
      let z' := up (hS T) T.mT T.k n q
      levelPoint S (n + 1) (red (n + 1) p) ∉ S.Ω (n + 1) →
      levelPoint S (n + 1) (red (n + 1) q) ∉ S.Ω (n + 1) →
      (∀ x ∈ block z (hS T), levelPoint S n (red n x) ∈ S.Ω n) →
      (∀ x ∈ block z' (hS T), levelPoint S n (red n x) ∈ S.Ω n) →
      (∀ s : Pts (hS T), trans Y z (hS T) s = 1) →
      (∀ s : Pts (hS T), trans Y z' (hS T) s = 1) →
      (q ≠ p → ‖(averaged T W (n + 1) i p : Mat) - 1‖ ≤ δ) →
      ‖(Y i x : Mat) - 1‖ ≤ 59 * Real.sqrt N * ((L : ℝ)^2 * ε) + δ := by
  obtain ⟨cax, hcax, h⟩ := critical_regular_exterior_link_on G hGc L hL₀
  refine ⟨cax, hcax, ?_⟩
  intro S T hSL hL hk hm U w hw ε δ hε hδ hSmall hData hGroup n hn x i
    red W Y p q z z' hp hq hz hz'
  exact h S T hSL hL hk hm U w hw ε δ hε hδ hSmall Set.univ ((regularDataOn_univ_iff S _ ε).2 hData)
    hGroup n hn x i hp hq (fun y hy => ⟨hz y hy, Set.mem_univ _⟩)
    (fun y hy => ⟨hz' y hy, Set.mem_univ _⟩)

/-- In the actual covering gauge box, every penultimate link with
both original ends exterior to the top domain satisfies the data bound. -/
theorem critical_regular_observation_exterior_link_on (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cax : ℝ, 0 < cax ∧
    ∀ (S T : SeqDom), S.L = L →
    ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
      (U : Cfg[S]) (w : Fine[T] → Matˣ), (∀ x, w x ∈ G.carrier) →
    ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → (L : ℝ)^2 * ε + δ ≤ cax →
      ∀ (Z : Set (Tor (ellT S.L S.mT))), RegularDataOn S Z (layerData S U) ε → (∀ c, layerData S U c ∈ G.carrier) →
    ∀ n, n < T.k → ∀ (r : ℕ) (c₀ : CoverSite),
      let t := n + 1
      let B := criticalRegularTopBox c₀ (r + 2)
      let D : ℝ := (r : ℝ) + 3
      let a := sp S.L S.k t
      let z := S.ef (reduceCover (SequenceAverages.N0 S) ((S.L : ℤ)^t • c₀))
      let red := criticalRegularSequenceReduction S T hL hk hm
      let W : Cfg[T] := Config.gauge (fun i x => U i (red 0 x)) w
      closedBall z ((D + 2) * a) ⊆ S.Ω n →
      closedBall z ((D + 2) * a) ⊆ Z →
      (∀ y : Level[T, t], levelPoint S t (red t y) ∈ closedBall z (D * a) →
        ∀ p : Pts (hS T), trans (averaged T W n) (up (hS T) T.mT T.k n y) (hS T) p = 1) →
      (∀ i c, c ∈ B.fineSites 1 0 → c + coverUnit i ∈ B.fineSites 1 0 →
        ‖(averaged T W t i (reduceCover (nn (hS T) T.mT T.k t) c) : Mat) - 1‖ ≤ δ) →
      ∀ (u : CoverSite) (i : Fin 4),
        (∀ d, |((Lz (hS T)) ^ n • u) d - ((Lz (hS T)) ^ t • c₀) d| ≤
          (r : ℤ) * (Lz (hS T))^t) →
        let x := reduceCover (nn (hS T) T.mT T.k n) u
        levelPoint S n (red n x) ∉ S.Ω t →
        levelPoint S n (red n (x + unit _ i)) ∉ S.Ω t →
        ‖(averaged T W n i x : Mat) - 1‖ ≤ 59 * Real.sqrt N * ((L : ℝ)^2 * ε) + δ := by
  obtain ⟨cax, hcax, hExterior⟩ := critical_regular_exterior_link_on G hGc L hL₀
  refine ⟨cax, hcax, ?_⟩
  intro S T hSL hL hk hm U w hw ε δ hε hδ hCut Z hData hGroup n hn r c₀
    t B D a z red W hBall hBallZ hAx hTop u i hNear x hOut hOut'
  have htT : t ≤ T.k := hn
  have htS : t ≤ S.k := htT.trans_eq hk.symm
  have ha : 0 ≤ a := (Lattices.sp_pos S.Lpos _).le
  let p := parent T n x
  let q := parent T n (x + unit _ i)
  obtain ⟨b, hbNear, hb, hb', hBlk, _, _⟩ :=
    critical_regular_cover_link_with_parent_box (hS T) T.mT T.k n t (by dsimp [t]; omega)
      (by dsimp [t]; omega) c₀ u i r hNear
  have hp : p = reduceCover (nn (hS T) T.mT T.k t) b :=
    critical_regular_cover_parent_from_block T hn u b hBlk
  have hTopBall (b' : CoverSite) (hB : b' ∈ B.fineSites 1 0) :
      levelPoint S t (red t (reduceCover (nn (hS T) T.mT T.k t) b')) ∈ closedBall z (D * a) := by
    have hRed : red t (reduceCover (nn (hS T) T.mT T.k t) b') =
        reduceCover (nn (hS S) S.mT S.k t) b' :=
      critical_regular_periodReduction_cover (critical_regular_sequence_period_dvd S T hL hk hm t) b'
    rw [hRed, Metric.mem_closedBall]
    have hClose := critical_regular_cover_top_distance S htS b' c₀ (r + 2)
      ((critical_regular_top_box_iff c₀ b' (r + 2)).1 hB)
    have hR : ((r + 2 : ℕ) : ℝ) ≤ D := by push_cast; dsimp only [D]; linarith
    exact hClose.trans (mul_le_mul_of_nonneg_right hR ha)
  have hpBall : levelPoint S t (red t p) ∈ closedBall z (D * a) := hp.symm ▸ hTopBall b hb
  have hqBall : levelPoint S t (red t q) ∈ closedBall z (D * a) := by
    rcases parent_neighbour T hn x i with hSame | hNext
    · exact (show q = p from hSame).symm ▸ hpBall
    · have hq : q = reduceCover (nn (hS T) T.mT T.k t) (b + coverUnit i) := by
        have hq : q = p + unit _ i := hNext
        rw [hq, hp, reduceCover_step]
      exact hq.symm ▸ hTopBall _ hb'
  have hOutsideParent (x' : Level[T, n]) (hout : levelPoint S n (red n x') ∉ S.Ω t) :
      levelPoint S t (red t (parent T n x')) ∉ S.Ω t := by
    intro hin
    have hPar : red t (parent T n x') = parent S n (red n x') :=
      critical_regular_reduction_parent S T hL hk hm hn x'
    have hnS : n < S.k := hn.trans_eq hk.symm
    exact hout ((parent_mem_Ω_iff S hnS (red n x')).1 (hPar ▸ hin))
  have hBlockInside (y : Level[T, t]) (hy : levelPoint S t (red t y) ∈ closedBall z (D * a)) :
      ∀ x' ∈ block (up (hS T) T.mT T.k n y) (hS T), levelPoint S n (red n x') ∈ S.Ω n ∩ Z := by
    intro x' hx'
    have hChild := critical_regular_projected_child_distance S T hL hk hm hn y x' hx'
    have hy' := Metric.mem_closedBall.mp hy
    have hyW : levelPoint S n (red n x') ∈ closedBall z ((D + 2) * a) := by
      apply Metric.mem_closedBall.mpr
      refine (dist_triangle _ (levelPoint S t (red t y)) z).trans ?_
      change dist (levelPoint S n (red n x')) (levelPoint S t (red t y)) +
        dist (levelPoint S t (red t y)) z ≤ (D + 2) * a
      change dist (levelPoint S n (red n x')) (levelPoint S t (red t y)) ≤ a / 2 at hChild
      nlinarith only [hChild, hy', ha]
    exact ⟨hBall hyW, hBallZ hyW⟩
  have hTop' : ‖(averaged T W t i p : Mat) - 1‖ ≤ δ := by rw [hp]; exact hTop i b hb hb'
  exact hExterior S T hSL hL hk hm U w hw ε δ hε hδ hCut Z hData hGroup n hn x i
    (hOutsideParent x hOut) (hOutsideParent _ hOut') (hBlockInside p hpBall) (hBlockInside q hqBall)
    (hAx p hpBall) (hAx q hqBall) (fun _ => hTop')
theorem critical_regular_observation_exterior_link (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cax : ℝ, 0 < cax ∧
    ∀ (S T : SeqDom), S.L = L →
    ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
      (U : Cfg[S]) (w : Fine[T] → Matˣ), (∀ x, w x ∈ G.carrier) →
    ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → (L : ℝ)^2 * ε + δ ≤ cax →
      RegularData S (layerData S U) ε → (∀ c, layerData S U c ∈ G.carrier) →
    ∀ n, n < T.k → ∀ (r : ℕ) (c₀ : CoverSite),
      let t := n + 1
      let B := criticalRegularTopBox c₀ (r + 2)
      let D : ℝ := (r : ℝ) + 3
      let a := sp S.L S.k t
      let z := S.ef (reduceCover (SequenceAverages.N0 S) ((S.L : ℤ)^t • c₀))
      let red := criticalRegularSequenceReduction S T hL hk hm
      let W : Cfg[T] := Config.gauge (fun i x => U i (red 0 x)) w
      closedBall z ((D + 2) * a) ⊆ S.Ω n →
      (∀ y : Level[T, t], levelPoint S t (red t y) ∈ closedBall z (D * a) →
        ∀ p : Pts (hS T), trans (averaged T W n) (up (hS T) T.mT T.k n y) (hS T) p = 1) →
      (∀ i c, c ∈ B.fineSites 1 0 → c + coverUnit i ∈ B.fineSites 1 0 →
        ‖(averaged T W t i (reduceCover (nn (hS T) T.mT T.k t) c) : Mat) - 1‖ ≤ δ) →
      ∀ (u : CoverSite) (i : Fin 4),
        (∀ d, |((Lz (hS T)) ^ n • u) d - ((Lz (hS T)) ^ t • c₀) d| ≤
          (r : ℤ) * (Lz (hS T))^t) →
        let x := reduceCover (nn (hS T) T.mT T.k n) u
        levelPoint S n (red n x) ∉ S.Ω t →
        levelPoint S n (red n (x + unit _ i)) ∉ S.Ω t →
        ‖(averaged T W n i x : Mat) - 1‖ ≤ 59 * Real.sqrt N * ((L : ℝ)^2 * ε) + δ := by
  obtain ⟨cax, hcax, h⟩ := critical_regular_observation_exterior_link_on G hGc L hL₀
  refine ⟨cax, hcax, ?_⟩
  intro S T hSL hL hk hm U w hw ε δ hε hδ hCut hData hGroup n hn r c₀ t B D a z red W hBall
  exact h S T hSL hL hk hm U w hw ε δ hε hδ hCut Set.univ ((regularDataOn_univ_iff S _ ε).2 hData)
    hGroup n hn r c₀ hBall (Set.subset_univ _)

end

end CoreLean.RetainedVariational