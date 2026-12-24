module

public import CoreLean.LAConstituents
public import CoreLean.LATermCorr
public import CoreLean.LAHatCells

@[expose] public section

/-! # The cube `□₀` of a cube of the step under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the constituents of the third kind are carried
with their cubes, `τ(□₀) = □'₀` for the image cube `□'`. The cube `□₀ = □^{∼5}` is the cell of side `12s` about the
corner `y = s(k + ½)` (`cube0_eq_cell`), and the corner is the point of the fine site `z` of `sk` shifted by the fixed
vector `(s/2, …, s/2)` (`cornerPt_eq_offset`); in the second setting the corner of the image cube is the point of
`τ(z)` shifted by the same vector (`kPt_imgIdx`, `stepSide_corr`).

* `mem_cell_offset_map`: for fine sites `z, x` of `X̂` and a real vector `v` for which the difference
  `(x − z)a₀ − v` is below half of both periods, `τ(x)` lies in the cell of a side `a` about `τ(z) + v` iff `x` lies in
  the cell about `z + v`: the coordinates of the two differences are the same real numbers (`ef_sub_vma`,
  `GridMap.valMinAbs_sub`), and on a circle the norm of a real number below half the period is its modulus.
* `cube0_site_near`: a fine site of `□₀` is within `7L^{m_M+m}` fine steps of `z` in every coordinate.
* `fineSet_cube0_map`: for a cube with the fine sites within `7L^{m_M+m}` of `z` in `X̂`, the fine sites of the image
  cube's `□'₀` are the images of those of `□₀`.
* `hatCells_cube0_map`: for a cube of the step `n`, the centres of `□'₀` are the images of those of `□₀`
  (`hatCells_map`). -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean

namespace GridMaps

open Lattices StepCubes RetainedSmallField

/-- **The corner of a cube of the step is its lattice point shifted by `s/2` in every direction.** -/
lemma cornerPt_eq_offset (S : SeqDom) (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) :
    cornerPt S m k = fun ν => kPt S m k ν + ((stepSide S m / 2 : ℝ) : AddCircle (ellT S.L S.mT)) := by
  funext ν
  unfold cornerPt kPt
  rw [← AddCircle.coe_add]
  congr 1
  ring

namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

variable {G : WGrid}

/-- **A cell about a fine site of `X̂` shifted by a fixed vector is carried** (see the module documentation). -/
lemma mem_cell_offset_map {z x : Site (SequenceAverages.N0 G.T)} (hz : z ∈ G.X) (hx : x ∈ G.X)
    (v : Fin 4 → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hsm : ∀ ν, 2 * |(((x ν - z ν).valMinAbs : ℤ) : ℝ) * SequenceAverages.a0 G.T - v ν| ≤ ellT G.T.L G.T.mT)
    (hsm' : ∀ ν, 2 * |(((x ν - z ν).valMinAbs : ℤ) : ℝ) * SequenceAverages.a0 G.T - v ν| ≤ ellT G.T'.L G.T'.mT) :
    G.T'.ef (G.τ.map x) ∈ cell a (fun ν => G.T'.ef (G.τ.map z) ν +
        ((v (G.τ.σ.symm ν) : ℝ) : AddCircle (ellT G.T'.L G.T'.mT))) ↔
      G.T.ef x ∈ cell a (fun ν => G.T.ef z ν + ((v ν : ℝ) : AddCircle (ellT G.T.L G.T.mT))) := by
  have hp : (0 : ℝ) < ellT G.T.L G.T.mT := Fact.out
  have hp' : (0 : ℝ) < ellT G.T'.L G.T'.mT := Fact.out
  -- the coordinates of the two differences are the same real numbers
  have hd : ∀ ν, G.T.ef x ν - (G.T.ef z ν + ((v ν : ℝ) : AddCircle (ellT G.T.L G.T.mT))) =
      (((((x ν - z ν).valMinAbs : ℤ) : ℝ) * SequenceAverages.a0 G.T - v ν : ℝ) : AddCircle (ellT G.T.L G.T.mT)) :=
    fun ν => by rw [← sub_sub, ef_sub_vma G.T x z ν, ← AddCircle.coe_sub]
  have hd' : ∀ ν, G.T'.ef (G.τ.map x) (G.τ.σ ν) -
      (G.T'.ef (G.τ.map z) (G.τ.σ ν) + ((v ν : ℝ) : AddCircle (ellT G.T'.L G.T'.mT))) =
      (((((x ν - z ν).valMinAbs : ℤ) : ℝ) * SequenceAverages.a0 G.T - v ν : ℝ) : AddCircle (ellT G.T'.L G.T'.mT)) :=
    fun ν => by rw [← sub_sub, ef_sub_vma G.T' _ _ (G.τ.σ ν), G.τ.valMinAbs_sub hx hz ν, a0_eq_real, ← AddCircle.coe_sub]
  have ha2 : (0 : ℝ) ≤ a / 2 := by linarith only [ha]
  rw [mem_cell, mem_cell, pi_norm_le_iff_of_nonneg ha2, pi_norm_le_iff_of_nonneg ha2]
  refine Iff.trans (Iff.symm G.τ.σ.forall_congr_right) (forall_congr' fun ν => ?_)
  simp only [Pi.sub_apply, Equiv.symm_apply_apply]
  -- below half of either period the norm on the circle is the modulus
  rw [hd ν, hd' ν, (AddCircle.norm_coe_eq_abs_iff _ hp'.ne').2 (by rw [abs_of_pos hp']; linarith only [hsm' ν]),
    (AddCircle.norm_coe_eq_abs_iff _ hp.ne').2 (by rw [abs_of_pos hp]; linarith only [hsm ν])]

/-- **A fine site within `7L^{m_M+m}a₀` of a fine site is within `7L^{m_M+m}` fine steps in every coordinate.** -/
lemma vma_le_of_norm (T : SeqDom) (P : ℕ) {x z : Site (SequenceAverages.N0 T)}
    (h : ‖T.ef x - T.ef z‖ ≤ 7 * ((P : ℝ) * SequenceAverages.a0 T)) (ν : Fin 4) :
    |(x ν - z ν).valMinAbs| ≤ 7 * (P : ℤ) := by
  have ha := CoreLean.SequenceAverages.a0_pos T
  rw [norm_ef_sub, ← mul_assoc] at h
  have h1 : (Blocks.dinf x z : ℝ) ≤ 7 * (P : ℝ) := le_of_mul_le_mul_right h ha
  have h2 : Blocks.dinf x z ≤ 7 * P := by exact_mod_cast h1
  have h3 : Blocks.cd (x ν - z ν) ≤ Blocks.dinf x z :=
    Finset.le_sup (f := fun μ => Blocks.cd (x μ - z μ)) (Finset.mem_univ ν)
  unfold Blocks.cd at h3
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3.trans h2

/-- **A fine site of a cell of a side `12s` about the shift of a fine site `z` by `s/2` is within `7s/a₀` fine
steps of `z`**, `s = L^{m_M+m}a₀`. -/
lemma cube0_site_near (T : SeqDom) (P : ℕ) {s : ℝ} (hs : s = (P : ℝ) * SequenceAverages.a0 T)
    {x z : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∈ cell (2 * (6 * s)) (fun ν => T.ef z ν + ((s / 2 : ℝ) : AddCircle (ellT T.L T.mT)))) (ν : Fin 4) :
    |(x ν - z ν).valMinAbs| ≤ 7 * (P : ℤ) := by
  have ha := CoreLean.SequenceAverages.a0_pos T
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  set w0 : Tor (ellT T.L T.mT) := fun _ => ((s / 2 : ℝ) : AddCircle (ellT T.L T.mT)) with hw0
  have h0 : ‖w0‖ ≤ s / 2 := (pi_norm_le_iff_of_nonneg (by linarith only [hs0])).2 fun μ =>
    (norm_coe_le (s / 2)).trans (le_of_eq (abs_of_nonneg (by linarith only [hs0])))
  have h1 : ‖T.ef x - (T.ef z + w0)‖ ≤ 2 * (6 * s) / 2 := mem_cell.1 hx
  have e : T.ef x - T.ef z = (T.ef x - (T.ef z + w0)) + w0 := by abel
  have t := norm_add_le (T.ef x - (T.ef z + w0)) w0
  refine vma_le_of_norm T P ?_ ν
  rw [e, ← hs]
  linarith only [t, h1, h0, hs0]

variable (hmM : G.S'.mM = G.S.mM) {m : ℕ}
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + m) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + m) ∣ SequenceAverages.N0 G.T')

include hmM hvd hdN hdN' in
/-- **The fine sites of `□'₀` are the images of those of `□₀`** (see the module documentation). -/
theorem fineSet_cube0_map (hmk : m ≤ G.S.k) (hmk' : m ≤ G.S'.k) (k : Fin 4 → Fin (stepQ G.S m))
    (hkX : crd G.T 0 (kPt G.S m k) ∈ G.X)
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 7 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S m k)) w ∈ G.X)
    (hsm : 2 * (8 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (8 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ)) :
    G.τ.map '' fineSet G.T (cube0 G.S m k) = fineSet G.T' (cube0 G.S' m (imgIdx hmM hvd hdN hdN' k hkX)) := by
  set P : ℕ := G.S.L ^ (G.S.mM + m) with hP
  set z : Site (SequenceAverages.N0 G.T) := crd G.T 0 (kPt G.S m k) with hzdef
  set s : ℝ := stepSide G.S m with hsdef
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hPa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
  have hs : s = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S m
  have hs' : stepSide G.S' m = s := stepSide_corr hmM m
  have hs0 : 0 ≤ s := by rw [hs]; exact hPa
  -- the periods are at least `16s`
  have hℓ : ellT G.T.L G.T.mT = (SequenceAverages.N0 G.T : ℝ) * SequenceAverages.a0 G.T :=
    ellT_eq_N G.T.Lpos (N0_eq G.T)
  have hℓ' : ellT G.T'.L G.T'.mT = (SequenceAverages.N0 G.T' : ℝ) * SequenceAverages.a0 G.T := by
    rw [← a0_eq_real (G := G)]; exact ellT_eq_N G.T'.Lpos (N0_eq G.T')
  have hsmR : 16 * ((P : ℝ) * SequenceAverages.a0 G.T) ≤ ellT G.T.L G.T.mT := by
    have h : ((2 * (8 * (P : ℤ)) : ℤ) : ℝ) ≤ (SequenceAverages.N0 G.T : ℝ) := by exact_mod_cast hsm.le
    push_cast at h
    have := mul_le_mul_of_nonneg_right h ha.le
    rw [hℓ]; linarith only [this]
  have hsmR' : 16 * ((P : ℝ) * SequenceAverages.a0 G.T) ≤ ellT G.T'.L G.T'.mT := by
    have h : ((2 * (8 * (P : ℤ)) : ℤ) : ℝ) ≤ (SequenceAverages.N0 G.T' : ℝ) := by exact_mod_cast hsm'.le
    push_cast at h
    have := mul_le_mul_of_nonneg_right h ha.le
    rw [hℓ']; linarith only [this]
  -- the differences from the shifted site are below half of both periods
  have hbound : ∀ d : ℤ, |d| ≤ 7 * (P : ℤ) →
      2 * |(d : ℝ) * SequenceAverages.a0 G.T - (fun _ : Fin 4 => s / 2) 0| ≤ 16 * ((P : ℝ) * SequenceAverages.a0 G.T) := by
    intro d hd
    have hdR : |(d : ℝ)| ≤ 7 * (P : ℝ) := by exact_mod_cast hd
    obtain ⟨hl, hu⟩ := abs_le.1 hdR
    have hu' := mul_le_mul_of_nonneg_right hu ha.le
    have hl' := mul_le_mul_of_nonneg_right hl ha.le
    have h : |(d : ℝ) * SequenceAverages.a0 G.T - s / 2| ≤ 8 * ((P : ℝ) * SequenceAverages.a0 G.T) :=
      abs_le.2 ⟨by rw [hs]; linarith only [hl', hPa], by rw [hs]; linarith only [hu', hPa]⟩
    show 2 * |(d : ℝ) * SequenceAverages.a0 G.T - s / 2| ≤ _
    linarith only [h]
  have hzX : z ∈ G.X := hkX
  -- the cubes as cells about the shifted sites
  have hz : G.T.ef z = kPt G.S m k := by
    have hkL := kPt_lat G.S m k
    rw [← hsdef, hs] at hkL
    exact ef_crd_of_lat G.T hkL
  have hz' : G.T'.ef (G.τ.map z) = kPt G.S' m (imgIdx hmM hvd hdN hdN' k hkX) :=
    (kPt_imgIdx hmM hvd hdN hdN' hmk' k hkX).symm
  have hc : cube0 G.S m k =
      cell (2 * (6 * s)) (fun ν => G.T.ef z ν + ((s / 2 : ℝ) : AddCircle (ellT G.T.L G.T.mT))) := by
    rw [cube0_eq_cell G.S hmk k, cornerPt_eq_offset, hz]
    rfl
  have hc' : cube0 G.S' m (imgIdx hmM hvd hdN hdN' k hkX) =
      cell (2 * (6 * s)) (fun ν => G.T'.ef (G.τ.map z) ν + ((s / 2 : ℝ) : AddCircle (ellT G.T'.L G.T'.mT))) := by
    rw [cube0_eq_cell G.S' hmk' _, cornerPt_eq_offset, hz', hs']
    rfl
  have hA : (0 : ℝ) ≤ 2 * (6 * s) := by linarith only [hs0]
  rw [hc, hc']
  ext x'
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxz : ∀ ν, |(x ν - z ν).valMinAbs| ≤ 7 * (P : ℤ) := cube0_site_near G.T P hs hx
    have hxX : x ∈ G.X := by
      have := hdeep _ hxz
      rwa [← ofs_vma z x] at this
    exact (mem_cell_offset_map hzX hxX (fun _ => s / 2) hA
      (fun ν => (hbound _ (hxz ν)).trans hsmR) (fun ν => (hbound _ (hxz ν)).trans hsmR')).2 hx
  · intro hx'
    have hb : ∀ ν, |(x' ν - G.τ.map z ν).valMinAbs| ≤ 7 * (P : ℤ) :=
      cube0_site_near G.T' P (s := s) (by rw [hs, a0_eq_real]) hx'
    set w : Fin 4 → ℤ := fun ν => (x' ν - G.τ.map z ν).valMinAbs with hw
    have hbσ : ∀ i, |(w ∘ G.τ.σ) i| ≤ 7 * (P : ℤ) := fun i => hb (G.τ.σ i)
    have hxX : ofs z (w ∘ G.τ.σ) ∈ G.X := hdeep _ hbσ
    have hτ : G.τ.map (ofs z (w ∘ G.τ.σ)) = x' := by
      refine (G.τ.map_ofs hzX hxX (fun i => by linarith only [hbσ i, hsm, hP0])
        (fun i => by linarith only [hbσ i, hsm', hP0])).trans ?_
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      exact (ofs_vma (G.τ.map z) x').symm
    have hv : ∀ ν, (ofs z (w ∘ G.τ.σ) ν - z ν).valMinAbs = w (G.τ.σ ν) := fun ν => by
      rw [← G.τ.valMinAbs_sub hxX hzX ν, hτ]
    refine ⟨ofs z (w ∘ G.τ.σ), ?_, hτ⟩
    refine (mem_cell_offset_map hzX hxX (fun _ => s / 2) hA (fun ν => ?_) (fun ν => ?_)).1 ?_
    · rw [hv ν]; exact (hbound _ (hb _)).trans hsmR
    · rw [hv ν]; exact (hbound _ (hb _)).trans hsmR'
    · rw [hτ]; exact hx'

include hmM hvd hdN hdN' in
/-- **The centres of `□'₀` are the images of those of `□₀`**, for a cube of the step `n` with the fine sites within
`8L^{m_M+n}` of the fine site of its corner in `X̂` (`hatCells_map`, `fineSet_cube0_map`). -/
theorem hatCells_cube0_map (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hm : m = G.n) (hmk : m ≤ G.S.k) (hmk' : m ≤ G.S'.k) (k : Fin 4 → Fin (stepQ G.S m))
    (hkX : crd G.T 0 (kPt G.S m k) ∈ G.X)
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 8 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S m k)) w ∈ G.X)
    (hsm : 2 * (8 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (8 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ)) :
    hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' (cube0 G.S' m (imgIdx hmM hvd hdN hdN' k hkX)) =
      (hatCells G.S G.n G.mw G.hmw G.hC hmn (cube0 G.S m k)).image G.cellMap := by
  subst hm
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  set z : Site (SequenceAverages.N0 G.T) := crd G.T 0 (kPt G.S G.n k) with hzdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hs : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hz : G.T.ef z = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [hs] at hkL
    exact ef_crd_of_lat G.T hkL
  refine hatCells_map hmM hvd hdN hdN' (by linarith only [hsm, hP0]) (by linarith only [hsm', hP0]) hmn hmn'
    (fineSet_cube0_map hmM hvd hdN hdN' hmk hmk' k hkX
      (fun w hw => hdeep w fun ν => (hw ν).trans (by linarith only [hP0])) hsm hsm') ?_
  -- a fine site of `□₀` is within `7L^{m_M+n}` of `z`, so its neighbours within `L^{m_M+n}` are within `8L^{m_M+n}`
  intro x hx w hw
  have hx' : G.T.ef x ∈ cell (2 * (6 * stepSide G.S G.n))
      (fun ν => G.T.ef z ν + ((stepSide G.S G.n / 2 : ℝ) : AddCircle (ellT G.T.L G.T.mT))) := by
    have e := cube0_eq_cell G.S hmk k
    rw [cornerPt_eq_offset, ← hz] at e
    have hx0 : G.T.ef x ∈ cube0 G.S G.n k := hx
    rw [e] at hx0
    exact hx0
  have hxz := cube0_site_near G.T P hs hx'
  rw [ofs_vma z x, ofs_ofs]
  refine hdeep _ fun ν => ?_
  rw [Pi.add_apply]
  have t := abs_add_le ((x ν - z ν).valMinAbs) (w ν)
  linarith only [t, hxz ν, hw ν]

end WGrid
end GridMaps
end CoreLean
