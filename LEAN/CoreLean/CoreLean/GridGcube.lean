module

public import CoreLean.NearDataY
public import CoreLean.GridPU
public import CoreLean.GridLocal

@[expose] public section

/-! # The local Green functions of the cubes under grid maps

The operator `G'_□` of a cube is the compressed inverse of `Δ'_𝖺(𝐔)` of the local sequence of `□` on the sites within
`ρ₀` of the centre of `□`. A grid map carries it to that of the image cube (`Gcube_map`), by `GridMap.cinv_map`: the
set of the sites within `ρ₀` maps onto that of the image cube (`GridMap.dist_cubeC_map`, `GridMap.box_image`), and the
operators agree at the sites of the set and their images (`local_DeltaS_pt`, with the scales of `cubeSpec_sc_map`,
whose bounds follow from `ρ₀ + M'a_{j+1}/2 ≤ ℓ/2` by `cubeSpec_small_rho` and `cubeSpec_small_off`). -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies LatticePaths SmallFieldDecay CompressedInverse

variable {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- The radii of the local sequence from the smallness of `ρ₀`. -/
lemma cubeSpec_small_rho {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM) {j : ℕ} (hj : j ≤ T.k)
    (c : Tor (ellT T.L T.mT)) {p : ℝ}
    (hsmall : (cubeSpec T e m' r hme heM j hj c).ρ 0 + ((T.L ^ m' : ℕ) : ℝ) * sp T.L T.k (j + 1) / 2 ≤ p / 2)
    (i : ℕ) (hi : i ≤ j + 1) :
    rhoI (cubeSpec T e m' r hme heM j hj c) i + ((T.L ^ m' : ℕ) : ℝ) * sp T.L T.k i / 2 ≤ p / 2 := by
  have h1 := cubeSpec_rhoI_le e m' r hme heM hj c i
  have h2 := sl_mono (T := T) (m := m') hi
  linarith

/-- The offsets from the centre in the cells, from the smallness of `ρ₀`, at a site within `ρ₀` of the centre. -/
lemma cubeSpec_small_off {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hj : (q.1 : ℕ) ≤ T.k) {p : ℝ}
    (hsmall : (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((T.L ^ m' : ℕ) : ℝ) * sp T.L T.k ((q.1 : ℕ) + 1) / 2 ≤ p / 2)
    {x : Site (SequenceAverages.N0 T)}
    (hx : dist (T.ef x) (cubeC hM hR (q := q)) ≤ (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)
    (i : ℕ) (hi : i ≤ (q.1 : ℕ) + 1) (μ : Fin 4) :
    |(((x μ - ciSite q μ).valMinAbs - rres T m' i x μ : ℤ) : ℝ) - 1 / 2| * eta T.L T.k ≤ p / 2 := by
  have he := eta_pos (k := T.k) T.Lpos
  -- the offset from the centre
  have hd : |(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - 1 / 2| * eta T.L T.k ≤
      (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 := by
    have h := norm_site_sub_half T x (cubeCI hM hR q) μ
    rw [← cubeC_eq] at h
    rw [ciSite_apply, ← h]
    exact (norm_le_pi_norm (T.ef x - cubeC hM hR (q := q)) μ).trans (by rw [← dist_eq_norm]; exact hx)
  -- the offset in the cell
  have hr : |((rres T m' i x μ : ℤ) : ℝ)| * eta T.L T.k ≤ ((T.L ^ m' : ℕ) : ℝ) * sp T.L T.k i / 2 := by
    have h1 : |((rres T m' i x μ : ℤ) : ℝ)| ≤ (Blocks.half T.L (m' + i) : ℝ) := by
      exact_mod_cast abs_rres_le x μ
    have hh : 2 * (Blocks.half T.L (m' + i) : ℝ) + 1 = ((T.L ^ (m' + i) : ℕ) : ℝ) := by
      exact_mod_cast Blocks.two_half_add_one T.L_odd (m' + i)
    rw [side_eq]
    nlinarith
  have h3 := sl_mono (T := T) (m := m') hi
  have h4 := cubeSpec_rhoI_le e m' r hme heM hj (cubeC hM hR (q := q)) 0
  have htri : |((((x μ - ciSite q μ).valMinAbs - rres T m' i x μ : ℤ) : ℝ)) - 1 / 2| ≤
      |(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - 1 / 2| + |((rres T m' i x μ : ℤ) : ℝ)| := by
    push_cast
    rw [show (((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - (rres T m' i x μ : ℝ) - 1 / 2 =
      ((((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - 1 / 2) - (rres T m' i x μ : ℝ) by ring]
    exact abs_sub _ _
  calc |((((x μ - ciSite q μ).valMinAbs - rres T m' i x μ : ℤ) : ℝ)) - 1 / 2| * eta T.L T.k
      ≤ (|(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - 1 / 2| + |((rres T m' i x μ : ℤ) : ℝ)|) * eta T.L T.k :=
        mul_le_mul_of_nonneg_right htri he.le
    _ ≤ p / 2 := by linarith

/-- The offsets from the centre of a site within the distance `ρ` of the centre: at most `R_d` for `ρ + a₀ ≤ R_d a₀`. -/
lemma abs_vma_le_of_dist (q : (WalkBridge.toScales T hM hR).Idx) {x : Site (SequenceAverages.N0 T)} {ρ : ℝ}
    (hx : dist (T.ef x) (cubeC hM hR (q := q)) ≤ ρ) {Rd : ℕ} (hRd : ρ + eta T.L T.k ≤ Rd * eta T.L T.k)
    (μ : Fin 4) : |(x μ - ciSite q μ).valMinAbs| ≤ (Rd : ℤ) := by
  have he := eta_pos (k := T.k) T.Lpos
  have hd : |(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - 1 / 2| * eta T.L T.k ≤ ρ := by
    have h := norm_site_sub_half T x (cubeCI hM hR q) μ
    rw [← cubeC_eq] at h
    rw [ciSite_apply, ← h]
    exact (norm_le_pi_norm (T.ef x - cubeC hM hR (q := q)) μ).trans (by rw [← dist_eq_norm]; exact hx)
  have h1 : |(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ)| ≤
      |(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - 1 / 2| + 1 / 2 := by
    have := abs_sub_abs_le_abs_sub (((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith
  have h2 : |(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ)| < (Rd : ℝ) := by
    have h3 : |(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ)| * eta T.L T.k < (Rd : ℝ) * eta T.L T.k := by nlinarith
    exact lt_of_mul_lt_mul_right h3 he.le
  have : |(x μ - ciSite q μ).valMinAbs| < (Rd : ℤ) := by exact_mod_cast h2
  omega

/-- The set of the sites within `ρ` of the centre of a cube. -/
def ballC (q : (WalkBridge.toScales T hM hR).Idx) (ρ : ℝ) : Set (Site (SequenceAverages.N0 T)) :=
  {x | dist (T.ef x) (cubeC hM hR (q := q)) ≤ ρ}

/-- **A grid map maps the ball of a cube onto that of the image cube**: into it, and onto it, for the boxes of the
radius `R_d` around the centre in `X`. -/
theorem GridMap.ballC_map (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n + 1)
    (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X) (hci : ciSite q ∈ X) {ρ : ℝ} (Rd : ℕ)
    (hRd : ρ + eta T.L T.k ≤ Rd * eta T.L T.k)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (Rd : ℤ)) → ofs (ciSite q) w ∈ X)
    (hN : 4 * (Rd : ℤ) < (SequenceAverages.N0 T : ℤ)) :
    ballC q ρ ⊆ X ∧ (∀ x ∈ ballC q ρ, τ.map x ∈ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q) ρ) ∧
      ∀ y ∈ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q) ρ, ∃ x ∈ ballC q ρ, τ.map x = y := by
  have hcc := τ.ciSite_cubeMap (hM' := hM') (hR' := hR') hk hL hmM q hq href hci
  have he' : eta T'.L T'.k = eta T.L T.k := by rw [hL, hk]
  have hΩX : ballC q ρ ⊆ X := fun x hx => by
    rw [ofs_vma (ciSite q) x]
    exact hbox _ fun μ => abs_vma_le_of_dist q hx hRd μ
  refine ⟨hΩX, fun x hx => ?_, fun y hy => ?_⟩
  · show dist (T'.ef (τ.map x)) (cubeC hM' hR' (q := τ.cubeMap hk q)) ≤ ρ
    rw [τ.dist_cubeC_map hk hL hmM q hq href hci (hΩX hx)]
    exact hx
  · have hoff : ∀ ν, |(y ν - τ.map (ciSite q) ν).valMinAbs| ≤ (Rd : ℤ) := fun ν => by
      rw [← hcc]
      exact abs_vma_le_of_dist (τ.cubeMap hk q) hy (by rw [he']; exact hRd) ν
    obtain ⟨z, hz, hzy⟩ := τ.box_image hci Rd (fun z hz => by
        rw [ofs_vma (ciSite q) z]
        exact hbox _ hz) (by exact_mod_cast hN.le) hoff
    have hzX : z ∈ X := by rw [ofs_vma (ciSite q) z]; exact hbox _ hz
    refine ⟨z, ?_, hzy⟩
    show dist (T.ef z) (cubeC hM hR (q := q)) ≤ ρ
    rw [← τ.dist_cubeC_map hk hL hmM q hq href hci hzX, hzy]
    exact hy

/-- **The part of a set in the Dirichlet domains under a grid map**: when `τ` maps `B ⊆ X` onto `B'` and the sets `D`, `D'`
correspond at the sites of `X`, it maps `D ∩ B` onto `D' ∩ B'`. -/
lemma GridMap.clip_map (τ : GridMap T T' n X) {B D : Set (Site (SequenceAverages.N0 T))}
    {B' D' : Set (Site (SequenceAverages.N0 T'))} (hB : B ⊆ X ∧ (∀ x ∈ B, τ.map x ∈ B') ∧ ∀ y ∈ B', ∃ x ∈ B, τ.map x = y)
    (hDc : ∀ x ∈ X, τ.map x ∈ D' ↔ x ∈ D) :
    D ∩ B ⊆ X ∧ (∀ x ∈ D ∩ B, τ.map x ∈ D' ∩ B') ∧ ∀ y ∈ D' ∩ B', ∃ x ∈ D ∩ B, τ.map x = y := by
  obtain ⟨hBX, hBmap, hB'⟩ := hB
  refine ⟨fun x hx => hBX hx.2, fun x hx => ⟨(hDc x (hBX hx.2)).2 hx.1, hBmap x hx.2⟩, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hB' y hy.2
  exact ⟨x, ⟨(hDc x (hBX hx)).1 hy.1, hx⟩, rfl⟩

/-- **A grid map carries the local Green function `G'_□` of a cube** to that of the image cube: the transport on the
ball `Ω` of the radius `ρ₀` around the centre carries the compressed inverse of `Δ'_𝖺(𝐔)` of the local sequence of `□`
on `Ω` to that of `τ□` on `Ω'`, for configurations related by `τ` on the box of the radius `R_d + R` around the centre
(`R_d a₀ ≥ ρ₀ + a₀`, `R ≥ 2 half + radW + 1` at the scales up to `j + 1`). -/
theorem Gcube_map {N : ℕ} (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ T.mM) (heM' : e + 1 ≤ T'.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hqn : (q.1 : ℕ) ≤ n) (hjk : (q.1 : ℕ) + 1 ≤ T.k)
    (hj : (q.1 : ℕ) ≤ T.k) (hj' : (q.1 : ℕ) ≤ T'.k)
    (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X) (hci : ciSite q ∈ X)
    {D : Set (Site (SequenceAverages.N0 T))} {D' : Set (Site (SequenceAverages.N0 T'))}
    (hDc : ∀ x ∈ X, τ.map x ∈ D' ↔ x ∈ D)
    (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    (hdom : ∀ x ∈ ballC q ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0),
      ∀ i, (q.1 : ℕ) ≤ i → i ≤ (q.1 : ℕ) + 1 → (T'.ef (τ.map x) ∈ T'.Ω i ↔ T.ef x ∈ T.Ω i))
    (hsmall : (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((T.L ^ m' : ℕ) : ℝ) * sp T.L T.k ((q.1 : ℕ) + 1) / 2 ≤ ellT T.L T.mT / 2)
    (hsmall' : (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((T.L ^ m' : ℕ) : ℝ) * sp T.L T.k ((q.1 : ℕ) + 1) / 2 ≤ ellT T'.L T'.mT / 2)
    (Rd R : ℕ) (hRd : (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 + eta T.L T.k ≤
      Rd * eta T.L T.k)
    (hRR : ∀ j', j' ≤ (q.1 : ℕ) + 1 →
      2 * (Blocks.half T.L j' : ℤ) + (radW (SequenceAverages.hS T) j' : ℤ) + 1 ≤ (R : ℤ))
    (hscT : ∀ z, ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq.sc z ≤ T.toDomSeq.sc z)
    (hbig : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (Rd : ℤ) + R) →
      ofs (ciSite q) w ∈ X ∧ τ.CorrAt U U' (ofs (ciSite q) w))
    (hN : 4 * ((Rd : ℤ) + R) < (SequenceAverages.N0 T : ℤ))
    (hN' : 4 * ((Rd : ℤ) + R) < (SequenceAverages.N0 T' : ℤ))
    (hK : IsUnit (ckern (piD (D ∩ ballC q ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq U
        (SFBounds.Wf (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom U))))
    (hK' : IsUnit (ckern (piD (D' ∩ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q)
        ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec T' e m' r hme heM' q.1 hj' (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom).toDomSeq U'
        (SFBounds.Wf (cubeSpec T' e m' r hme heM' q.1 hj' (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom U'))))
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL (D ∩ ballC q ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0))
      (cinv (piD (D ∩ ballC q ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)))
        (DeltaS ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq U
          (SFBounds.Wf (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom U)) g) =
      cinv (piD (D' ∩ ballC (hM := hM') (hR := hR') (τ.cubeMap hk q)
          ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)))
        (DeltaS ((cubeSpec T' e m' r hme heM' q.1 hj' (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom).toDomSeq U'
          (SFBounds.Wf (cubeSpec T' e m' r hme heM' q.1 hj' (cubeC hM' hR' (q := τ.cubeMap hk q))).toSeqDom U'))
        (τ.transportL (D ∩ ballC q ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0)) g) := by
  have hRdR : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (Rd : ℤ)) → ∀ i, |w i| ≤ (Rd : ℤ) + R := fun w hw i => by
    have := hw i; omega
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := τ.clip_map (τ.ballC_map hk hL hmM q (by omega) href hci Rd hRd
    (fun w hw => (hbig w (hRdR w hw)).1) (by omega)) hDc
  refine τ.cinv_map hΩX hΩmap hΩ' (fun x hx v => ?_) hK hK' g
  -- the agreement of the operators at a site of the ball
  have hxX := hΩX hx
  replace hx := hx.2
  have hsc := cubeSpec_sc_map (hM' := hM') (hR' := hR') τ hk hL hmM hme heM heM' q hqn hjk hj hj' href hci hxX
    (hdom x hx) (fun i hi => cubeSpec_small_rho hme heM hj _ hsmall i hi)
    (fun i hi => cubeSpec_small_rho hme heM hj _ hsmall' i hi)
    (fun i hi μ => cubeSpec_small_off hme heM q hj hsmall hx i hi μ)
    (fun i hi μ => cubeSpec_small_off hme heM q hj hsmall' hx i hi μ)
  have hsc1 := localSc_le (cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))) x
  have hscj : ((cubeSpec T e m' r hme heM q.1 hj (cubeC hM hR (q := q))).toSeqDom).toDomSeq.sc x ≤
      (q.1 : ℕ) + 1 := hsc1
  have hox : ∀ μ, |(x μ - ciSite q μ).valMinAbs| ≤ (Rd : ℤ) := fun μ => abs_vma_le_of_dist q hx hRd μ
  have hR0 : (0 : ℤ) ≤ (R : ℤ) := by positivity
  refine local_DeltaS_pt τ hk hL _ _ U U' _ v hxX hsc (by omega) R hscT (fun w hw => ?_)
    (hRR _ hscj) (by omega) (by omega)
  have e : ofs x w = ofs (ciSite q) ((fun μ => (x μ - ciSite q μ).valMinAbs) + w) := by
    conv_lhs => rw [ofs_vma (ciSite q) x]
    rw [ofs_ofs]
  rw [e]
  refine hbig _ fun i => ?_
  rw [Pi.add_apply]
  have := hox i
  have := hw i
  exact (abs_add_le _ _).trans (by omega)

end GridMaps
end CoreLean
