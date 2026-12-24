module

public import CoreLean.GridDG32
public import CoreLean.GridDG29

@[expose] public section

/-! # `lem:derived-grid-maps`, DG12f: the bounds at `Z^{∼-2}` are carried

* `mem_of_dist_tildeNeg`: a point within the distance `ns` of `Z^{∼-n}` lies in `Z` (a point of `Z^{∼-n}` lies in a cube
  of `Z^{∼-n}`, whose cubes `n` steps away lie in `Z`, `cell_sub_tildeNeg_iff`).
* `WGrid.tildeNeg_fine_map`: the grid map carries the fine sites of `Z^{∼-n}` onto those of `Z'^{∼-n}`.
* `WGrid.agree_of_tildeNeg`: two configurations equal at the corresponding bonds of `Z` agree on the boxes of the radius
  `4` about a site of `Z^{∼-2}` and its image, if `5a₀ ≤ 2s`.
* `WGrid.bounds_transfer`: so the plaquettes at the plaquettes of `Z'^{∼-2}` and the currents at its bonds are those of
  `Z^{∼-2}` (`plaq_agree`, `current_agree`), and the bounds `eq:pair-space-derived` hold on `Z'^{∼-2}` if they hold
  on `Z^{∼-2}`.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex RetainedVariational SequenceOperators
  LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A point within `ns` of `Z^{∼-n}` lies in `Z`.** -/
lemma mem_of_dist_tildeNeg (S : SeqDom) {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {n : ℕ} {Y : Set (Tor (ellT S.L S.mT))} {z y : Tor (ellT S.L S.mT)} (hz : z ∈ tildeNeg S s n Y)
    (hy : ‖y - z‖ ≤ n * s) : y ∈ Y := by
  obtain ⟨c, hcL, hzc, hcsub⟩ := WGrid.mem_tildeNeg_cell S hz
  have hcells := (cell_sub_tildeNeg_iff S hs hM hp hcL n).1 hcsub
  have hd : ‖y - c‖ ≤ (2 * n + 1 : ℕ) * s / 2 := by
    calc ‖y - c‖ = ‖(y - z) + (z - c)‖ := by congr 1; abel
      _ ≤ ‖y - z‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ n * s + s / 2 := add_le_add hy (mem_cell.1 hzc)
      _ = (2 * n + 1 : ℕ) * s / 2 := by push_cast; ring
  obtain ⟨r, hr, hyr⟩ := exists_latVec_mem_cell hs hd
  exact hcells r hr hyr

namespace WGrid

variable (G : WGrid)

/-- **The grid map carries the fine sites of `Z^{∼-n}` onto those of `Z'^{∼-n}`.** -/
theorem tildeNeg_fine_map {a b hZ : ℕ} (hZo : 2 * hZ + 1 = G.S.L ^ (a + b))
    (hab : a + b ≤ G.T.mT + G.T.k) (hab' : a + b ≤ G.T'.mT + G.T'.k) (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ)
    {C : Set (Tor (ellT G.T.L G.T.mT))} (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b))
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))} (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b))
    (hZX : G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C ⊆ G.X)
    (hZZ : G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a b) C' =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C))
    (n : ℕ) (hR : 2 * ((2 * hZ + 1) * n + hZ) < SequenceAverages.N0 G.T)
    (hR' : 2 * ((2 * hZ + 1) * n + hZ) < SequenceAverages.N0 G.T') :
    G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) a b) n (cubesOf G.T (piSide (S := G.T) a b) C)) =
      G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') a b) n (cubesOf G.T' (piSide (S := G.T') a b) C') := by
  have hs : piSide (S := G.T) a b = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [piSide_eq_a0, hZo]; rfl
  have hs' : piSide (S := G.T') a b = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T' := by
    rw [piSide_eq_a0, hZo, show G.T'.L = G.S.L from G.hL]
  have hpos : 0 < piSide (S := G.T) a b := by rw [hs]; have := CoreLean.SequenceAverages.a0_pos G.T; positivity
  have hpos' : 0 < piSide (S := G.T') a b := by rw [hs']; have := CoreLean.SequenceAverages.a0_pos G.T'; positivity
  have hM : 0 < 2 * G.T.L ^ (G.T.mT + G.T.k - (a + b)) := by have := G.T.Lpos; positivity
  have hM' : 0 < 2 * G.T'.L ^ (G.T'.mT + G.T'.k - (a + b)) := by have := G.T'.Lpos; positivity
  have hp := ellT_eq_piSide G.T hab
  have hp' := ellT_eq_piSide G.T' hab'
  ext y'
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxZ : G.T.ef x ∈ cubesOf G.T (piSide (S := G.T) a b) C :=
      mem_of_dist_tildeNeg G.T hpos hM hp hx (by rw [sub_self, norm_zero]; positivity)
    exact (G.ef_tildeNeg_map hZo hab hab' hvd hC hC' hZX hZZ n hR hR' (hZX hxZ)).1 hx
  · intro hy'
    have hy'Z : G.T'.ef y' ∈ cubesOf G.T' (piSide (S := G.T') a b) C' :=
      mem_of_dist_tildeNeg G.T' hpos' hM' hp' hy' (by rw [sub_self, norm_zero]; positivity)
    have hmem : y' ∈ G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a b) C' := hy'Z
    rw [hZZ] at hmem
    obtain ⟨x, hxZ, rfl⟩ := hmem
    exact ⟨x, (G.ef_tildeNeg_map hZo hab hab' hvd hC hC' hZX hZZ n hR hR' (hZX hxZ)).2 hy', rfl⟩

/-- **Configurations equal at the corresponding bonds of `Z` agree on the boxes of the radius `4` about a site of
`Z^{∼-2}` and its image.** -/
theorem agree_of_tildeNeg {a b : ℕ} (hab : a + b ≤ G.T.mT + G.T.k)
    {C : Set (Tor (ellT G.T.L G.T.mT))} (hZX : G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C ⊆ G.X)
    (W : Config N (SequenceAverages.N0 G.T)) (W' : Config N (SequenceAverages.N0 G.T'))
    (hWW' : ∀ μ y, y ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C) μ → W' (G.τ.σ μ) (G.τ.map y) = W μ y)
    (h5 : 5 * SequenceAverages.a0 G.T ≤ 2 * piSide (S := G.T) a b)
    (hN : 2 * 5 < SequenceAverages.N0 G.T) (hN' : 2 * 5 < SequenceAverages.N0 G.T')
    {x : Site (SequenceAverages.N0 G.T)}
    (hx : G.T.ef x ∈ tildeNeg G.T (piSide (S := G.T) a b) 2 (cubesOf G.T (piSide (S := G.T) a b) C)) :
    AgreeP G.τ.σ W W' x (G.τ.map x) 4 := by
  have hpos : 0 < piSide (S := G.T) a b := by
    rw [piSide_eq_a0]; have := CoreLean.SequenceAverages.a0_pos G.T; have := pow_pos G.T.Lpos (a + b); positivity
  have hM : 0 < 2 * G.T.L ^ (G.T.mT + G.T.k - (a + b)) := by have := G.T.Lpos; positivity
  have hp := ellT_eq_piSide G.T hab
  -- the sites within `5` of `x` lie in `Z`
  have hin : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 5) → ofs x w ∈ G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C := by
    intro w hw
    refine mem_of_dist_tildeNeg G.T hpos hM hp hx ?_
    rw [norm_ef_sub]
    have h1 := dinf_ofs_le (S := G.T) x (r := 5) (fun i => by exact_mod_cast hw i)
    have h2 : (Blocks.dinf (ofs x w) x : ℝ) ≤ 5 := by exact_mod_cast h1
    have := CoreLean.SequenceAverages.a0_pos G.T
    push_cast
    nlinarith
  have hx0 : x ∈ G.X := hZX (by have := hin 0 (fun i => by simp); rwa [GridMaps.ofs_zero] at this)
  have hN10 : (10 : ℤ) < SequenceAverages.N0 G.T := by exact_mod_cast hN
  have hN10' : (10 : ℤ) < SequenceAverages.N0 G.T' := by exact_mod_cast hN'
  have hsm : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 5) → (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ)) := by
    intro w hw
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hw i
      linarith
    · have := hw i
      linarith
  intro v hv μ
  have hv5 : ∀ i, |v i| ≤ 5 := fun i => (hv i).trans (by norm_num)
  have hve : ∀ i, |((v + Pi.single μ (1 : ℤ) : Fin 4 → ℤ)) i| ≤ 5 := fun i => by
    have : |v i| ≤ 4 := by exact_mod_cast hv i
    by_cases hi : i = μ
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]
      calc |v i + 1| ≤ |v i| + |1| := abs_add_le _ _
        _ ≤ 5 := by simp; linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]; linarith
  have hb : ofs x v ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C) μ := by
    refine ⟨hin v hv5, ?_⟩
    have e : ofs x v + unit _ μ = ofs x (v + Pi.single μ 1) := by rw [ofs_add_single, one_smul]
    rw [e]; exact hin _ hve
  have hm := G.τ.map_ofs hx0 (hZX (hin v hv5)) (hsm v hv5).1 (hsm v hv5).2
  rw [← hm]
  exact hWW' μ _ hb

/-- **The bounds at `Z^{∼-2}` are carried to `Z'^{∼-2}`** (see the module documentation). -/
theorem bounds_transfer [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput) {a b hZ : ℕ}
    (hZo : 2 * hZ + 1 = G.S.L ^ (a + b))
    (hab : a + b ≤ G.T.mT + G.T.k) (hab' : a + b ≤ G.T'.mT + G.T'.k) (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ)
    {C : Set (Tor (ellT G.T.L G.T.mT))} (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b))
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))} (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b))
    (hZX : G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C ⊆ G.X)
    (hZZ : G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a b) C' =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C))
    (hR : 2 * ((2 * hZ + 1) * 2 + hZ) < SequenceAverages.N0 G.T)
    (hR' : 2 * ((2 * hZ + 1) * 2 + hZ) < SequenceAverages.N0 G.T')
    (W : Config N (SequenceAverages.N0 G.T)) (W' : Config N (SequenceAverages.N0 G.T'))
    (hWW' : ∀ μ y, y ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C) μ → W' (G.τ.σ μ) (G.τ.map y) = W μ y)
    (h5 : 5 * SequenceAverages.a0 G.T ≤ 2 * piSide (S := G.T) a b)
    (hN : 2 * 5 < SequenceAverages.N0 G.T) (hN' : 2 * 5 < SequenceAverages.N0 G.T')
    (aC : ℂ) (Kp Kc B : ℝ)
    (hP : ∀ μ ν x, μ ≠ ν → PlaqIn (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) a b) 2
      (cubesOf G.T (piSide (S := G.T) a b) C)) μ ν x → hs ((plaq W μ ν x : Mat) - 1) ≤ Kp)
    (hJ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) a b) 2
      (cubesOf G.T (piSide (S := G.T) a b) C)) μ → B * ‖current aC hG W μ x‖ ≤ Kc) :
    (∀ μ ν x', μ ≠ ν → PlaqIn (G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') a b) 2
      (cubesOf G.T' (piSide (S := G.T') a b) C')) μ ν x' → hs ((plaq W' μ ν x' : Mat) - 1) ≤ Kp) ∧
    (∀ μ x', x' ∈ bondsOf (G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') a b) 2
      (cubesOf G.T' (piSide (S := G.T') a b) C')) μ → B * ‖current aC hG W' μ x'‖ ≤ Kc) := by
  have hpos : 0 < piSide (S := G.T) a b := by
    rw [piSide_eq_a0]; have := CoreLean.SequenceAverages.a0_pos G.T; have := pow_pos G.T.Lpos (a + b); positivity
  have hM : 0 < 2 * G.T.L ^ (G.T.mT + G.T.k - (a + b)) := by have := G.T.Lpos; positivity
  have hp := ellT_eq_piSide G.T hab
  set A := G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) a b) 2 (cubesOf G.T (piSide (S := G.T) a b) C) with hA_def
  have hA : A ⊆ G.X := fun x hx =>
    hZX (mem_of_dist_tildeNeg G.T hpos hM hp hx (by rw [sub_self, norm_zero]; positivity))
  have hAA' := G.tildeNeg_fine_map hZo hab hab' hvd hC hC' hZX hZZ 2 hR hR'
  have hag : ∀ x ∈ A, AgreeP G.τ.σ W W' x (G.τ.map x) 4 := fun x hx =>
    G.agree_of_tildeNeg hab hZX W W' hWW' h5 hN hN' hx
  constructor
  · intro μ' ν' x' hμν hP'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
    rw [← hAA'] at hP'
    obtain ⟨x, hxA, rfl⟩ := hP'.1
    have hPA := (G.plaqIn_map hA (hA hxA) μ ν).2 hP'
    rw [plaq_agreeP ((hag x hxA).mono (by norm_num)) μ ν]
    exact hP μ ν x (fun h => hμν (congrArg G.τ.σ h)) hPA
  · intro μ' x' hb'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    rw [← hAA'] at hb'
    obtain ⟨x, hxb, rfl⟩ := G.bondsOf_pre hA hb'
    rw [current_agreeP hG aC (hag x hxb.1) μ]
    exact hJ μ x hxb

end WGrid

end GridMaps
end CoreLean
