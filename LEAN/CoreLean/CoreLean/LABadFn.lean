module

public import CoreLean.StepCubeZeta
public import CoreLean.ScaleCubes
public import CoreLean.LAGoodCubes
public import CoreLean.LAStepIdx

@[expose] public section

/-! # The bad functions under a grid map: the cubes about a point

BALABAN_CORE.tex, `eq:bad-function`: `b_{m+1} = 1 − Σ_{□ ∈ 𝒢_{m+1}} ζ^{(m)}_□`. At a point `y`, only the cubes `□` with
`ζ_□(y) ≠ 0` contribute, and their corners `sk` lie within `2s` of `y` (`near_of_scaleZeta_ne`: `ζ₀(t) = 0` for
`|t| ≥ 2/3`, `cubeZeta_support`). A fine site within `ra₀` of another is an offset of it by at most `r` (`fine_near`), so
the fine site of the corner is an offset of the site by at most `2L^{m_M+m}` (`corner_fine_near`). Under a grid map, the
cube about `x` corresponds to the cube about `τx` with the image corner (`imgIdx`, `kPt_imgIdx`), the terms agree
(`badTerm_map`: `isGood_map`, `stepZeta_map`), and the sums agree over the non-vanishing terms (`badFn_map`,
`Finset.sum_bij_ne_zero`), for a site whose fine sites within `11L^{m_M+m}` lie in `X̂`.
* `norm_rep_le`, `near_of_scaleZeta_ne`, `fine_near`, `corner_fine_near`, `kPt_lat_pi`, `cellMap_kPt_lat`, `imgIdx`,
  `kPt_imgIdx`, `badTerm_map`, `badFn_map`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- The norm of a point of the circle is at most the absolute value of its representative. -/
lemma norm_rep_le {p : ℝ} [Fact (0 < p)] (z : AddCircle p) : ‖z‖ ≤ |rep p z| := by
  conv_lhs => rw [← coe_rep p z]
  exact norm_coe_le _

/-- **The corner of a cube whose function does not vanish at `y` lies within `2s` of `y`.** -/
lemma near_of_scaleZeta_ne (S : SeqDom) {m : ℕ} (k : Fin 4 → Fin (stepQ S m)) {y : Tor (ellT S.L S.mT)}
    (h : scaleZeta S m k y ≠ 0) : ∀ ν, ‖y ν - kPt S m k ν‖ ≤ 2 * stepSide S m := by
  intro ν
  have hs := stepSide_pos S m
  have h1 := cubeZeta_support (ellT S.L S.mT) (stepSide S m) hs k y h ν
  have h2 := norm_rep_le (y ν - ((stepSide S m * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)))
  have e : y ν - kPt S m k ν = (y ν - ((stepSide S m * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))) +
      ((stepSide S m / 2 : ℝ) : AddCircle (ellT S.L S.mT)) := by
    unfold kPt
    rw [sub_add, ← AddCircle.coe_sub]
    congr 2; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 := norm_coe_le (p := ellT S.L S.mT) (stepSide S m / 2)
  rw [abs_of_pos (by linarith only [hs])] at h3
  linarith only [h1, h2, h3, hs]

/-- **A fine site within `ra₀` of another is an offset of it by at most `r`.** -/
lemma fine_near (T : SeqDom) {x z : Site (SequenceAverages.N0 T)} {r : ℕ}
    (h : ‖T.ef z - T.ef x‖ ≤ (r : ℝ) * SequenceAverages.a0 T) :
    z = ofs x (fun ν => (z ν - x ν).valMinAbs) ∧ ∀ ν, |(z ν - x ν).valMinAbs| ≤ (r : ℤ) := by
  refine ⟨ofs_vma x z, fun ν => ?_⟩
  rw [norm_ef_sub] at h
  have ha := CoreLean.SequenceAverages.a0_pos T
  have hd : Blocks.dinf z x ≤ r := by
    have : (Blocks.dinf z x : ℝ) ≤ r := le_of_mul_le_mul_right h ha
    exact_mod_cast this
  have hcd : Blocks.cd (z ν - x ν) ≤ Blocks.dinf z x :=
    Finset.le_sup (f := fun ν => Blocks.cd (z ν - x ν)) (Finset.mem_univ ν)
  have : (z ν - x ν).valMinAbs.natAbs ≤ r := hcd.trans hd
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

/-- **The fine site of the corner of a cube about a point near `x`**: if `ζ_□(𝐞x) ≠ 0`, the fine site of `sk` is
`x + w`, `|w| ≤ 2L^{m_M+m}`. -/
lemma corner_fine_near (S : SeqDom) {m : ℕ} (k : Fin 4 → Fin (stepQ S m)) {x : Site (SequenceAverages.N0 S)}
    (h : scaleZeta S m k (S.ef x) ≠ 0) :
    ∃ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 2 * ((S.L ^ (S.mM + m) : ℕ) : ℤ)) ∧ crd S 0 (kPt S m k) = ofs x w := by
  set P : ℕ := S.L ^ (S.mM + m) with hPdef
  have hs : stepSide S m = (P : ℝ) * SequenceAverages.a0 S := CoreLean.RetainedSmallField.stepSide_eq S m
  have hkL : kPt S m k ∈ Lat (ellT S.L S.mT) ((P : ℝ) * SequenceAverages.a0 S) := by
    rw [← hs]; exact kPt_lat S m k
  have hy₀ : S.ef (crd S 0 (kPt S m k)) = kPt S m k := ef_crd_of_lat S hkL
  have hn : ∀ ν, ‖S.ef x ν - kPt S m k ν‖ ≤ 2 * stepSide S m := near_of_scaleZeta_ne S k h
  have hnorm : ‖S.ef (crd S 0 (kPt S m k)) - S.ef x‖ ≤ ((2 * P : ℕ) : ℝ) * SequenceAverages.a0 S := by
    rw [hy₀]
    refine (pi_norm_le_iff_of_nonneg (by have := CoreLean.SequenceAverages.a0_pos S; positivity)).2 fun ν => ?_
    have := hn ν
    rw [hs] at this
    have e : ‖(kPt S m k - S.ef x) ν‖ = ‖S.ef x ν - kPt S m k ν‖ := norm_sub_rev (kPt S m k ν) (S.ef x ν)
    rw [e]
    push_cast
    linarith only [this]
  obtain ⟨e, hb⟩ := fine_near S hnorm
  exact ⟨_, fun ν => by have := hb ν; push_cast at this; exact this, e⟩


namespace WGrid

variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM) {m : ℕ}
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + m) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + m) ∣ SequenceAverages.N0 G.T')

/-- The lattice point `sk` as a point of the lattice of the grid `π_m` of the walk torus. -/
lemma kPt_lat_pi (k : Fin 4 → Fin (stepQ G.S m)) :
    kPt G.S m k ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM m) := by
  have e : piSide (S := G.T) G.S.mM m = stepSide G.S m := by
    unfold piSide gridSide stepSide; push_cast; rfl
  rw [e]; exact kPt_lat G.S m k

include hmM hvd hdN hdN' in
/-- The image of the corner of a cube with its fine site in `X̂` lies on the lattice of the second setting. -/
lemma cellMap_kPt_lat (k : Fin 4 → Fin (stepQ G.S m)) (hkX : crd G.T 0 (kPt G.S m k) ∈ G.X) :
    G.cellMap (kPt G.S m k) ∈ Lat (ellT G.S'.L G.S'.mT) (stepSide G.S' m) := by
  have h := G.cellMap_lat hvd hdN hdN' (kPt_lat_pi k) hkX
  have e : stepSide G.S' m = piSide (S := G.T') G.S.mM m := by
    unfold piSide gridSide stepSide; rw [hmM]; push_cast; rfl
  rw [e]; exact h

/-- **The image cube** of a cube with its corner's fine site in `X̂`. -/
def imgIdx (k : Fin 4 → Fin (stepQ G.S m)) (hkX : crd G.T 0 (kPt G.S m k) ∈ G.X) : Fin 4 → Fin (stepQ G.S' m) :=
  stepIdxOf G.S' (G.cellMap (kPt G.S m k)) (cellMap_kPt_lat hmM hvd hdN hdN' k hkX)

lemma kPt_imgIdx (hm' : m ≤ G.S'.k) (k : Fin 4 → Fin (stepQ G.S m)) (hkX : crd G.T 0 (kPt G.S m k) ∈ G.X) :
    kPt G.S' m (imgIdx hmM hvd hdN hdN' k hkX) = G.cellMap (kPt G.S m k) := by
  funext ν
  exact (stepIdxOf_spec G.S' hm' (G.cellMap (kPt G.S m k)) (cellMap_kPt_lat hmM hvd hdN hdN' k hkX) ν).symm

end WGrid

namespace WGrid

variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM) {m : ℕ} (hmn : m ≤ G.n)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + m) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + m) ∣ SequenceAverages.N0 G.T')
  {M M' : ℕ} (hM : 0 < M) (hMe : Even M) (hp : ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hM' : 0 < M') (hMe' : Even M') (hp' : ellT G.S'.L G.S'.mT = M' * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3 : 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT)
  (h3' : 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
  {x : Site (SequenceAverages.N0 G.T)}
  (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 11 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) → ofs x w ∈ G.X)

include hmn hvd hdN hdN' hM hMe hp hM' hMe' hp' hsm hsm' h3 h3' hdeep in
/-- **The terms of the bad functions at corresponding cubes agree.** -/
lemma badTerm_map (k : Fin 4 → Fin (stepQ G.S m)) {w : Fin 4 → ℤ}
    (hw : ∀ ν, |w ν| ≤ 2 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) (hkw : crd G.T 0 (kPt G.S m k) = ofs x w)
    (hkX : crd G.T 0 (kPt G.S m k) ∈ G.X) :
    (if IsGood G.S' m (imgIdx hmM hvd hdN hdN' k hkX) then
        scaleZeta G.S' m (imgIdx hmM hvd hdN hdN' k hkX) (G.T'.ef (G.τ.map x)) else 0) =
      (if IsGood G.S m k then scaleZeta G.S m k (G.T.ef x) else 0) := by
  set P : ℕ := G.S.L ^ (G.S.mM + m) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hmk : m + 1 ≤ G.S.k := by have := G.hjk; omega
  have hmk' : m + 1 ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hx : x ∈ G.X := by
    have := hdeep 0 (fun ν => by rw [Pi.zero_apply, abs_zero]; positivity)
    rwa [GridMaps.ofs_zero] at this
  set k' := imgIdx hmM hvd hdN hdN' k hkX with hk'def
  have hkk : kPt G.S' m k' = G.cellMap (kPt G.S m k) := kPt_imgIdx hmM hvd hdN hdN' (by omega) k hkX
  have hgood : IsGood G.S m k ↔ IsGood G.S' m k' := by
    refine isGood_map hmn hmk hmk' hmM hM hMe hp hM' hMe' hp' k k' hkk.symm
      (by linarith only [hsm, hP0]) (by linarith only [hsm', hP0]) fun t ht => ?_
    rw [hkw, ofs_ofs]
    refine hdeep _ fun ν => ?_
    rw [Pi.add_apply]
    have hti : |t ν| ≤ 9 := abs_le.2 ⟨by linarith only [(ht ν).1], (ht ν).2⟩
    have h1 : |(P : ℤ) * t ν| ≤ 9 * (P : ℤ) := by
      rw [abs_mul, abs_of_nonneg hP0]; have := mul_le_mul_of_nonneg_left hti hP0; linarith only [this]
    exact (abs_add_le _ _).trans (by linarith only [hw ν, h1])
  have hz : scaleZeta G.S' m k' (G.T'.ef (G.τ.map x)) = scaleZeta G.S m k (G.T.ef x) := by
    have := stepZeta_map hmM k k' (c₀ := kPt G.S m k) (kPt_lat_pi k) (fun ν => rfl)
      (fun ν => by rw [← hkk]; rfl) hkX h3 h3' hx
    exact this
  by_cases hg : IsGood G.S m k
  · rw [if_pos (hgood.1 hg), if_pos hg, hz]
  · rw [if_neg (fun h => hg (hgood.2 h)), if_neg hg]

end WGrid

namespace WGrid

variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM) {m : ℕ} (hmn : m ≤ G.n)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + m) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + m) ∣ SequenceAverages.N0 G.T')
  (hab : G.S.mM + m ≤ G.T.mT + G.T.k) (hab' : G.S.mM + m ≤ G.T'.mT + G.T'.k)
  {M M' : ℕ} (hM : 0 < M) (hMe : Even M) (hp : ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hM' : 0 < M') (hMe' : Even M') (hp' : ellT G.S'.L G.S'.mT = M' * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3 : 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT)
  (h3' : 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
  {x : Site (SequenceAverages.N0 G.T)}
  (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 11 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) → ofs x w ∈ G.X)

include hmM hmn hvd hdN hdN' hab hab' hM hMe hp hM' hMe' hp' hsm hsm' h3 h3' hdeep in
/-- **The bad functions at `x` and at `τx` agree** (`b_{m+1}`, `m ≤ n`), for a site whose fine sites within
`11L^{m_M+m}` lie in `X̂`. -/
theorem badFn_map : badFn G.S' m (G.T'.ef (G.τ.map x)) = badFn G.S m (G.T.ef x) := by
  set P : ℕ := G.S.L ^ (G.S.mM + m) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hm : m ≤ G.S.k := by have := G.hjk; omega
  have hm' : m ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hx : x ∈ G.X := by
    have := hdeep 0 (fun ν => by rw [Pi.zero_apply, abs_zero]; positivity)
    rwa [GridMaps.ofs_zero] at this
  -- the corner of a cube about `x` has its fine site deep in `X̂`
  have hcorner : ∀ k : Fin 4 → Fin (stepQ G.S m), scaleZeta G.S m k (G.T.ef x) ≠ 0 →
      ∃ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 2 * (P : ℤ)) ∧ crd G.T 0 (kPt G.S m k) = ofs x w :=
    fun k hk => corner_fine_near G.S k hk
  have hkX : ∀ k : Fin 4 → Fin (stepQ G.S m), scaleZeta G.S m k (G.T.ef x) ≠ 0 → crd G.T 0 (kPt G.S m k) ∈ G.X :=
    fun k hk => by
      obtain ⟨w, hw, hkw⟩ := hcorner k hk
      rw [hkw]; exact hdeep w fun ν => by linarith only [hw ν, hP0]
  have hζ : ∀ k : Fin 4 → Fin (stepQ G.S m),
      (if IsGood G.S m k then scaleZeta G.S m k (G.T.ef x) else 0) ≠ 0 → scaleZeta G.S m k (G.T.ef x) ≠ 0 :=
    fun k h => by
      by_cases hg : IsGood G.S m k
      · rwa [if_pos hg] at h
      · rw [if_neg hg] at h; exact absurd rfl h
  unfold badFn
  congr 1
  refine (Finset.sum_bij_ne_zero (fun k _ hk => imgIdx hmM hvd hdN hdN' k (hkX k (hζ k hk)))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
  · -- injectivity
    intro k₁ _ h₁ k₂ _ h₂ e
    have e' : G.cellMap (kPt G.S m k₁) = G.cellMap (kPt G.S m k₂) := by
      rw [← kPt_imgIdx hmM hvd hdN hdN' hm' k₁ (hkX k₁ (hζ k₁ h₁)),
        ← kPt_imgIdx hmM hvd hdN hdN' hm' k₂ (hkX k₂ (hζ k₂ h₂)), e]
    have e'' := G.cellMap_injOnL (kPt_lat_pi k₁) (kPt_lat_pi k₂) (hkX k₁ (hζ k₁ h₁)) (hkX k₂ (hζ k₂ h₂)) e'
    exact stepIdx_unique G.S hm k₁ k₂ fun ν => congrFun e'' ν
  · -- surjectivity
    intro k' _ hk'
    have hζ' : scaleZeta G.S' m k' (G.T'.ef (G.τ.map x)) ≠ 0 := by
      by_cases hg : IsGood G.S' m k'
      · rwa [if_pos hg] at hk'
      · rw [if_neg hg] at hk'; exact absurd rfl hk'
    obtain ⟨w', hw', hkw'⟩ := corner_fine_near G.S' k' (x := G.τ.map x) hζ'
    have hkw'' : crd G.T' 0 (kPt G.S' m k') = ofs (G.τ.map x) w' := hkw'
    have hP' : ((G.S'.L ^ (G.S'.mM + m) : ℕ) : ℤ) = (P : ℤ) := by rw [hmM, show G.S'.L = G.S.L from G.hL]
    rw [hP'] at hw'
    have hx₁ : ofs x (w' ∘ G.τ.σ) ∈ G.X := hdeep _ fun ν =>
      (hw' (G.τ.σ ν)).trans (by linarith only [hP0])
    have hsmall : ∀ i, 2 * |(w' ∘ G.τ.σ) i| < (SequenceAverages.N0 G.T : ℤ) ∧
        2 * |(w' ∘ G.τ.σ) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
      have h : |(w' ∘ G.τ.σ) i| ≤ 2 * (P : ℤ) := hw' (G.τ.σ i)
      exact ⟨by linarith only [h, hsm, hP0], by linarith only [h, hsm', hP0]⟩
    have hτx₁ : G.τ.map (ofs x (w' ∘ G.τ.σ)) = crd G.T' 0 (kPt G.S' m k') := by
      refine (G.τ.map_ofs hx hx₁ (fun i => (hsmall i).1) (fun i => (hsmall i).2)).trans ?_
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, hkw'']
    -- the fine site `x + w'` lies on the lattice of `π_m`
    have hlat' : kPt G.S' m k' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM m) := by
      have e : piSide (S := G.T') G.S.mM m = stepSide G.S' m := by
        unfold piSide gridSide stepSide; rw [hmM]; push_cast; rfl
      rw [e]; exact kPt_lat G.S' m k'
    have hy' : G.T'.ef (crd G.T' 0 (kPt G.S' m k')) = kPt G.S' m k' := latPt_spec G.T' hlat'
    have hin' : Blocks.InLat G.T'.L (G.S.mM + m) (G.τ.map (ofs x (w' ∘ G.τ.σ))) := by
      rw [hτx₁]; exact inLat_of_mem_lat G.T' (by rw [hy']; exact hlat')
    have hin : Blocks.InLat G.T.L (G.S.mM + m) (ofs x (w' ∘ G.τ.σ)) :=
      (G.inLat_map_iff (a := G.S.mM) (b := m) hab hab' hvd hx₁).2 hin'
    have hcL : G.T.ef (ofs x (w' ∘ G.τ.σ)) ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM m) := mem_lat_of_inLat G.T hin
    have hcL' : G.T.ef (ofs x (w' ∘ G.τ.σ)) ∈ Lat (ellT G.S.L G.S.mT) (stepSide G.S m) := by
      have e : piSide (S := G.T) G.S.mM m = stepSide G.S m := by unfold piSide gridSide stepSide; push_cast; rfl
      rw [e] at hcL; exact hcL
    set k := stepIdxOf G.S (G.T.ef (ofs x (w' ∘ G.τ.σ))) hcL' with hkdef
    have hkP : kPt G.S m k = G.T.ef (ofs x (w' ∘ G.τ.σ)) := by
      funext ν; exact (stepIdxOf_spec G.S hm _ hcL' ν).symm
    have hkw : crd G.T 0 (kPt G.S m k) = ofs x (w' ∘ G.τ.σ) := by rw [hkP, crd_ef0]
    have hkX' : crd G.T 0 (kPt G.S m k) ∈ G.X := by rw [hkw]; exact hx₁
    have himg : imgIdx hmM hvd hdN hdN' k hkX' = k' := by
      refine stepIdx_unique G.S' hm' _ _ fun ν => ?_
      have e := kPt_imgIdx hmM hvd hdN hdN' hm' k hkX'
      have e2 : G.cellMap (kPt G.S m k) = kPt G.S' m k' := by
        unfold cellMap; rw [hkw, hτx₁, hy']
      exact congrFun (e.trans e2) ν
    have hterm := badTerm_map hmM hmn hvd hdN hdN' hM hMe hp hM' hMe' hp' hsm hsm' h3 h3' hdeep k (fun ν => hw' (G.τ.σ ν)) hkw hkX'
    rw [himg] at hterm
    have hfk : (if IsGood G.S m k then scaleZeta G.S m k (G.T.ef x) else 0) ≠ 0 := hterm ▸ hk'
    refine ⟨k, Finset.mem_univ _, hfk, ?_⟩
    exact himg
  · -- the terms
    intro k _ hk
    obtain ⟨w, hw, hkw⟩ := hcorner k (hζ k hk)
    exact (badTerm_map hmM hmn hvd hdN hdN' hM hMe hp hM' hMe' hp' hsm hsm' h3 h3' hdeep k hw hkw
      (hkX k (hζ k hk))).symm

end WGrid

end GridMaps
end CoreLean
