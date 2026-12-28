module

public import CoreLean.RemUnions
public import CoreLean.GridU8
public import CoreLean.GridU10
public import CoreLean.GridDG32
public import CoreLean.LACellEquiv
public import CoreLean.LABallCells

@[expose] public section

/-! # The sites of the gauge-fixing terms with a given union, and their images

BALABAN_CORE.tex, proof of `lem:remainder-local` and `prop:localised-action`(ii): the gauge-fixing terms of `𝐕_g(Y)` are
indexed by the sites `y ∈ Γ_{n+1}` of `T^{(n+1)}` whose union `Y_y` of the cells of `π_n` about the point of `y`
(`yUnion`) is `Y` (`Vg`). The point of such a site lies within `a = Ma_n` of the corner `⌊rep x/a⌋a` of the first cell
of `Y_y` (`near_first_cell`); so if the fine sites within `3L^{m_M+n}` of the cell centres of `Y` lie in `X̂`, the site
`y` has an image `y'` with `up y' = τ_n(up y)` (`gamma_corr` at the offset `0`), its union is the image of `Y_y`
(`ballCells_map` and `upN_τn`), and every site of the second setting with the union the image of `Y` arises so
(`ySitesEquiv`).
* `vma_of_coe_eq`, `near_first_cell`, `side_eq_P`, `levelPoint_succ`, `ysite_X`, `ysite_exists`, `ballCells_crd_X`,
  `ysite_union`, `inLat_upN'`, `cells_eq_of_image_eq`, `site_pre`, `ysite_pre`, `ysite_deep`, `ySitesEquiv`, `ySitesEquiv_up`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **A small representative congruent to a small real number is that number.** -/
lemma vma_of_coe_eq {ℓ a₀ r : ℝ} [Fact (0 < ℓ)] {M : ℕ} (hℓ : ℓ = (M : ℝ) * a₀) (ha₀ : 0 < a₀) {v : ℤ}
    (hv : |(v : ℝ)| * 2 ≤ (M : ℝ)) (hr : |r| < ℓ / 2)
    (h : (((v : ℝ) * a₀ : ℝ) : AddCircle ℓ) = (r : AddCircle ℓ)) : (v : ℝ) * a₀ = r := by
  have h0 : (((v : ℝ) * a₀ - r : ℝ) : AddCircle ℓ) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).1 h0
  rw [zsmul_eq_mul] at hm
  have hℓ0 : 0 < ℓ := Fact.out
  have hva : |(v : ℝ) * a₀| ≤ ℓ / 2 := by
    rw [abs_mul, abs_of_pos ha₀, hℓ]
    have := mul_le_mul_of_nonneg_right hv ha₀.le
    linarith only [this]
  have hlt : |(m : ℝ) * ℓ| < ℓ := by
    rw [hm]
    have := abs_sub ((v : ℝ) * a₀) r
    linarith only [this, hva, hr]
  have hm0 : m = 0 := by
    rw [abs_mul, abs_of_pos hℓ0] at hlt
    have h1 : |(m : ℝ)| < 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hℓ0.le
      linarith only [this, hlt]
    have h2 : |m| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h2
    omega
  rw [hm0] at hm
  simp at hm
  linarith only [hm]

/-- **The first cell about a fine site**: the cell with the corners `⌊rep(x_ν)/a⌋a` is a cell about the point of `x₀`,
and `x₀` lies within `P` fine spacings of its fine site, `a = Pa₀`, `2P < N₀`. -/
lemma near_first_cell (T : SeqDom) (P : ℕ) (hP0 : 0 < P) (hP : 2 * P < SequenceAverages.N0 T)
    (x₀ : Site (SequenceAverages.N0 T)) :
    let a : ℝ := (P : ℝ) * SequenceAverages.a0 T
    let c₀ : Tor (ellT T.L T.mT) := fun ν =>
      (((⌊rep (ellT T.L T.mT) (T.ef x₀ ν) / a⌋ : ℤ) : ℝ) * a : AddCircle (ellT T.L T.mT))
    c₀ ∈ StepCubes.ballCells a (T.ef x₀) ∧ T.ef (crd T 0 c₀) = c₀ ∧
      ∀ ν, |(x₀ ν - crd T 0 c₀ ν).valMinAbs| ≤ (P : ℤ) := by
  intro a c₀
  have ha0 := CoreLean.SequenceAverages.a0_pos T
  have hapos : 0 < a := by positivity
  have hl : ellT T.L T.mT = (SequenceAverages.N0 T : ℝ) * SequenceAverages.a0 T :=
    ellT_eq_N T.Lpos (SequenceAverages.N0_eq T)
  have hlat : c₀ ∈ Lat (ellT T.L T.mT) ((P : ℝ) * SequenceAverages.a0 T) := fun ν =>
    ⟨⌊rep (ellT T.L T.mT) (T.ef x₀ ν) / a⌋, rfl⟩
  have hcrd : T.ef (crd T 0 c₀) = c₀ := ef_crd_of_lat T (k := P) hlat
  refine ⟨Finset.mem_image.2 ⟨fun _ => 0, Finset.mem_univ _, ?_⟩, hcrd, fun ν => ?_⟩
  · funext ν
    show ((((⌊rep (ellT T.L T.mT) (T.ef x₀ ν) / a⌋ + (((0 : Fin 2) : ℕ) : ℤ) : ℤ) : ℝ) * a : ℝ) :
      AddCircle (ellT T.L T.mT)) = _
    simp only [Fin.val_zero, Nat.cast_zero, add_zero]
    rfl
  · set t := rep (ellT T.L T.mT) (T.ef x₀ ν) with ht
    have f1 := Int.floor_le (t / a)
    have f2 := Int.lt_floor_add_one (t / a)
    have g1 := mul_le_mul_of_nonneg_right f1 hapos.le
    have g2 := mul_lt_mul_of_pos_right f2 hapos
    have hta : t / a * a = t := by field_simp
    set r := t - (⌊t / a⌋ : ℝ) * a with hr
    have hr0 : 0 ≤ r := by rw [hr]; linarith only [g1, hta]
    have hra : r < a := by rw [hr]; linarith only [g2, hta]
    -- the difference in the torus
    have hd := ef_sub_vma T x₀ (crd T 0 c₀) ν
    rw [hcrd] at hd
    have hd2 : T.ef x₀ ν - c₀ ν = (r : AddCircle (ellT T.L T.mT)) := by
      show T.ef x₀ ν - ((((⌊t / a⌋ : ℤ) : ℝ) * a : ℝ) : AddCircle (ellT T.L T.mT)) = _
      conv_lhs => rw [← coe_rep (ellT T.L T.mT) (T.ef x₀ ν)]
      rw [← AddCircle.coe_sub]
    rw [hd2] at hd
    have hv : |((x₀ ν - crd T 0 c₀ ν).valMinAbs : ℝ)| * 2 ≤ (SequenceAverages.N0 T : ℝ) := by
      have := ZMod.natAbs_valMinAbs_le (x₀ ν - crd T 0 c₀ ν)
      have h' : (((x₀ ν - crd T 0 c₀ ν).valMinAbs.natAbs : ℕ) : ℝ) * 2 ≤ (SequenceAverages.N0 T : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right 2 this).trans (Nat.div_mul_le_self _ 2)
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    have hrl : |r| < ellT T.L T.mT / 2 := by
      rw [abs_of_nonneg hr0, hl]
      have h2 : (2 * P : ℝ) < (SequenceAverages.N0 T : ℝ) := by exact_mod_cast hP
      have := mul_lt_mul_of_pos_right h2 ha0
      linarith only [this, hra]
    have heq := vma_of_coe_eq hl ha0 hv hrl hd.symm
    have h1 : |((x₀ ν - crd T 0 c₀ ν).valMinAbs : ℝ)| * SequenceAverages.a0 T ≤ (P : ℝ) * SequenceAverages.a0 T := by
      rw [← abs_of_pos ha0, ← abs_mul, abs_of_pos ha0, heq, abs_of_nonneg hr0]; exact hra.le
    have h2 : |((x₀ ν - crd T 0 c₀ ν).valMinAbs : ℝ)| ≤ (P : ℝ) := le_of_mul_le_mul_right h1 ha0
    exact_mod_cast h2

/-- The side of the cells of `π_n` is `Pa₀`, `P = L^{m_M+n}`. -/
lemma side_eq_P (S : SeqDom) (n : ℕ) :
    ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n = ((S.L ^ (S.mM + n) : ℕ) : ℝ) * SequenceAverages.a0 S := by
  unfold sp; push_cast; rw [pow_add, mul_assoc]

/-- The point of a site of `T^{(n+1)}` is the point of the fine site of its first end. -/
lemma levelPoint_succ (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k)
    (y : Site (MultiscaleAverages.nn (hS S) S.mT S.k (n + 1))) :
    RetainedGauge.levelPoint S (n + 1) y =
      S.ef (upN (hS S) S.mT S.k n (MultiscaleAverages.up (hS S) S.mT S.k n y)) :=
  levelPoint_eq_ef S hn y

namespace WGrid

variable {G : WGrid}

/-- **A site whose union of cells is a set of cells deep in `X̂`**: the fine site of its first end and the sites within
`2L^{m_M+n}` of it lie in `X̂`. -/
lemma ysite_X (Y : Finset (Tor (ellT G.T.L G.T.mT)))
    (hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (x₀ : Site (SequenceAverages.N0 G.T))
    (hY : StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n) (G.T.ef x₀) = Y) :
    ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x₀ w ∈ G.X := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hP0 : 0 < P := pow_pos G.S.Lpos _
  obtain ⟨hc₀, hcrd, hnear⟩ := near_first_cell G.T P hP0 (by omega) x₀
  have ha : ((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n = (P : ℝ) * SequenceAverages.a0 G.T := side_eq_P G.S G.n
  rw [ha] at hY
  set c₀ : Tor (ellT G.T.L G.T.mT) := fun ν => ((((⌊rep (ellT G.T.L G.T.mT) (G.T.ef x₀ ν) /
    ((P : ℝ) * SequenceAverages.a0 G.T)⌋ : ℤ) : ℝ) * ((P : ℝ) * SequenceAverages.a0 G.T) : ℝ) :
      AddCircle (ellT G.T.L G.T.mT)) with hc₀def
  have hc₀Y : c₀ ∈ Y := hY ▸ hc₀
  have hnear' : ∀ i, |(x₀ i - crd G.T 0 c₀ i).valMinAbs| ≤ (P : ℤ) := hnear
  intro w hw
  have e := ofs_vma (crd G.T 0 c₀) x₀
  rw [e, ofs_ofs]
  refine hreg c₀ hc₀Y _ fun i => ?_
  have h1 := hnear' i
  have h2 := hw i
  rw [Pi.add_apply]
  exact (abs_add_le _ _).trans (by linarith only [h1, h2])

end WGrid

namespace WGrid

variable {G : WGrid} (hmM : G.S'.mM = G.S.mM) (hn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
  (hn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
  (hsm' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
  (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
  (Y : Finset (Tor (ellT G.T.L G.T.mT)))
  (hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
    ofs (crd G.T 0 c) w ∈ G.X)

include hsm hsm' hO2 hreg in
/-- **The image site** of a site of `Γ_{n+1}` whose union of cells is `Y`. -/
lemma ysite_exists (y : Site (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k (G.n + 1)))
    (hyΓ : RetainedGauge.levelPoint G.S (G.n + 1) y ∈ G.S.Γ (G.n + 1)) (hyY : yUnion G.S G.n y = Y) :
    ∃ y' : Site (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k (G.n + 1)),
      MultiscaleAverages.up (hS G.S') G.S'.mT G.S'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y) ∧
      RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1) := by
  set z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n) :=
    MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y with hz
  have hY0 : StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
      (G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n z)) = Y := by
    rw [← hyY]; unfold yUnion; rw [levelPoint_succ G.S G.hjk y]; rfl
  have hXw := ysite_X Y hreg hsm _ hY0
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hXw 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this
  have hzX0 : upN (hS G.T) G.T.mT G.T.k G.n (ofs z 0) ∈ G.X := by rwa [GridMaps.ofs_zero]
  have hgc := G.gamma_corr (z := z) 0 hzX hzX0 (fun i => by simp; omega) (fun i => by simp; omega)
    (by rw [GridMaps.ofs_zero]; exact hO2 _ hzX)
  obtain ⟨y', hy'1, hy'2⟩ := hgc.1 ⟨y, by rw [GridMaps.ofs_zero], hyΓ⟩
  have hz0 : (0 : Fin 4 → ℤ) ∘ G.τ.σ.symm = 0 := rfl
  exact ⟨y', by rw [hy'1, hz0, GridMaps.ofs_zero], hy'2⟩

include hn hn' hvd hsm hsm' in
/-- **The fine sites of the cells about a fine site deep in `X̂` lie in `X̂`.** -/
lemma ballCells_crd_X {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X)
    (hX : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x₀ w ∈ G.X)
    {c : Tor (ellT G.T.L G.T.mT)}
    (hc : c ∈ StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n) (G.T.ef x₀)) :
    crd G.T 0 c ∈ G.X := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨w, hw, h1, -⟩ := ballCells_cell_ofs hn hn' hvd hx₀ (by omega) (by omega) rfl j
  rw [h1, crd_ef0]
  exact hX w hw

include hmM hn hn' hvd hsm hsm' in
/-- **The union of the image site is the image of the union**, for a site whose fine site is deep in `X̂`. -/
lemma ysite_union (y : Site (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k (G.n + 1)))
    (hX : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y)) w ∈ G.X)
    (y' : Site (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k (G.n + 1)))
    (hy' : MultiscaleAverages.up (hS G.S') G.S'.mT G.S'.k G.n y' =
      G.τn (MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y)) :
    yUnion G.S' G.n y' = (yUnion G.S G.n y).image G.cellMap := by
  set z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n) :=
    MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y with hz
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hX 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this
  have hk' : G.n + 1 ≤ G.S'.k := by have := G.hjk; rw [G.hk]; exact this
  have e1 : yUnion G.S G.n y = StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
      (G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n z)) := by
    unfold yUnion; rw [levelPoint_succ G.S G.hjk y]; rfl
  have e2 : yUnion G.S' G.n y' = StepCubes.ballCells (((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k G.n)
      (G.T'.ef (upN (hS G.T') G.T'.mT G.T'.k G.n (G.τn z))) := by
    unfold yUnion; rw [levelPoint_succ G.S' hk' y']
    exact congrArg (fun u => StepCubes.ballCells (((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k G.n)
      (G.T'.ef (upN (hS G.T') G.T'.mT G.T'.k G.n u))) hy'
  rw [e1, e2, G.upN_τn hzX]
  exact ballCells_map hn hn' hmM hvd hzX hX (by omega) (by omega)

/-- The fine site of a site of level `n` of the second setting lies on the lattice of level `n`. -/
lemma inLat_upN' (z : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k G.n)) :
    Blocks.InLat G.T'.L G.n (upN (hS G.T') G.T'.mT G.T'.k G.n z) := by
  rw [upN_eq_upTo, ← RetainedUnit.ups_eq_upTo]
  exact RetainedUnit.inLat_ups G.T' G.n_le_kT' z

/-- **Sets of cells deep in `X̂` with equal images are equal.** -/
lemma cells_eq_of_image_eq {A B : Finset (Tor (ellT G.T.L G.T.mT))}
    (hA : ∀ c ∈ A, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (hB : ∀ c ∈ B, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (h : A.image G.cellMap = B.image G.cellMap) : A = B := by
  have key : ∀ {A B : Finset (Tor (ellT G.T.L G.T.mT))},
      (∀ c ∈ A, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X) →
      (∀ c ∈ B, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X) →
      A.image G.cellMap = B.image G.cellMap → A ⊆ B := fun {A B} hA hB h c hc => by
    have : G.cellMap c ∈ B.image G.cellMap := h ▸ Finset.mem_image_of_mem _ hc
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 this
    have := G.cellMap_injOnL (hB b hb).1 (hA c hc).1 (hB b hb).2 (hA c hc).2 e
    exact this ▸ hb
  exact Finset.Subset.antisymm (key hA hB h) (key hB hA h.symm)

include hmM hn hn' hvd hsm hsm' hreg in
/-- **A site of level `n` of the second setting whose union is the image of `Y` is `τ_n` of a site whose fine site is
deep in `X̂` and whose union is `Y`.** -/
lemma site_pre (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (z' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k G.n))
    (hz'Y : StepCubes.ballCells (((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k G.n)
      (G.T'.ef (upN (hS G.T') G.T'.mT G.T'.k G.n z')) = Y.image G.cellMap) :
    ∃ z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n), G.τn z = z' ∧
      (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
        ofs (upN (hS G.T) G.T.mT G.T.k G.n z) v ∈ G.X) ∧
      StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
        (G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n z)) = Y := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hP0 : 0 < P := pow_pos G.S.Lpos _
  set x₀' := upN (hS G.T') G.T'.mT G.T'.k G.n z' with hx₀'
  -- the union of `y'` about its fine site
  have ha' : ((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k G.n = (P : ℝ) * SequenceAverages.a0 G.T' := by
    rw [side_eq_P G.S' G.n, hmM, show G.S'.L = G.S.L from G.hL]; rfl
  have hY0' : StepCubes.ballCells ((P : ℝ) * SequenceAverages.a0 G.T') (G.T'.ef x₀') = Y.image G.cellMap := by
    rw [← hz'Y, ← ha']
  -- its first cell is the image of a cell of `Y`
  obtain ⟨hc₀, hcrd, hnear⟩ := near_first_cell G.T' P hP0 (by have := G.hL; show 2 * P < _; omega) x₀'
  set c₀' : Tor (ellT G.T'.L G.T'.mT) := fun ν => ((((⌊rep (ellT G.T'.L G.T'.mT) (G.T'.ef x₀' ν) /
    ((P : ℝ) * SequenceAverages.a0 G.T')⌋ : ℤ) : ℝ) * ((P : ℝ) * SequenceAverages.a0 G.T') : ℝ) :
      AddCircle (ellT G.T'.L G.T'.mT)) with hc₀'def
  have hc₀'Y : c₀' ∈ Y.image G.cellMap := hY0' ▸ hc₀
  have hnear' : ∀ i, |(x₀' i - crd G.T' 0 c₀' i).valMinAbs| ≤ (P : ℤ) := hnear
  obtain ⟨c₀, hc₀Y, hc₀e⟩ := Finset.mem_image.1 hc₀'Y
  have hcX : crd G.T 0 c₀ ∈ G.X := by
    have := hreg c₀ hc₀Y 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this
  have hcrd' : crd G.T' 0 c₀' = G.τ.map (crd G.T 0 c₀) := by
    rw [← hc₀e]; unfold cellMap; exact crd_ef0 _
  -- the fine site of `y'` is the image of a fine site deep in `X̂`
  set w' : Fin 4 → ℤ := fun i => (x₀' i - crd G.T' 0 c₀' i).valMinAbs with hw'
  obtain ⟨w, hw⟩ : ∃ w : Fin 4 → ℤ, w = w' ∘ G.τ.σ := ⟨_, rfl⟩
  have hww : w ∘ G.τ.σ.symm = w' := by
    rw [hw, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  set x₀ := ofs (crd G.T 0 c₀) w with hx₀
  have hwP : ∀ i, |w i| ≤ (P : ℤ) := fun i => by rw [hw]; exact hnear' _
  have hP3 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hx₀X : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 2 * (P : ℤ)) → ofs x₀ v ∈ G.X := fun v hv => by
    rw [hx₀, ofs_ofs]
    refine hreg c₀ hc₀Y _ fun i => ?_
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (by linarith only [hwP i, hv i])
  have hx₀in : x₀ ∈ G.X := by
    have := hx₀X 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this
  have hxx : G.τ.map x₀ = x₀' := by
    have hsmall : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ) ∧ 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) :=
      fun i => by
        have h3 : 2 * (3 * (P : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hsm
        have h4 : 2 * (3 * (P : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast hsm'
        constructor <;> linarith only [hwP i, h3, h4, hP3]
    rw [hx₀, G.τ.map_ofs hcX hx₀in (fun i => (hsmall i).1) (fun i => (hsmall i).2), ← hcrd', hww]
    exact (ofs_vma (crd G.T' 0 c₀') x₀').symm
  -- the site of level `n` below `x₀`
  have hvdn : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.n + 0) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
    (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ (by omega))).trans (hvd h μ)
  have hlat0 : Blocks.InLat G.T.L (G.n + 0) x₀ :=
    (G.inLat_map_iff (a := G.n) (b := 0) (by omega) (by omega) hvdn hx₀in).2 (hxx ▸ inLat_upN' z')
  set z := crd G.T G.n (G.T.ef x₀) with hz
  have hzx : upN (hS G.T) G.T.mT G.T.k G.n z = x₀ := upN_crd G.T G.n G.n_le_kT x₀ hlat0
  have hτz : G.τn z = z' := by
    apply RetainedUnit.ups_injective' (hS G.T') G.T'.mT G.T'.k G.n G.n_le_kT'
    rw [RetainedUnit.ups_eq_upTo, RetainedUnit.ups_eq_upTo, ← upN_eq_upTo, ← upN_eq_upTo,
      G.upN_τn (hzx ▸ hx₀in), hzx, hxx]
  refine ⟨z, hτz, fun v hv => by rw [hzx]; exact hx₀X v hv, ?_⟩
  -- the unions have equal images
  have himg := ballCells_map hn hn' hmM hvd hx₀in hx₀X (by omega) (by omega)
  rw [hxx, ha', hY0'] at himg
  rw [hzx]
  refine cells_eq_of_image_eq (fun c hc => ⟨?_, ?_⟩) (fun c hc => ⟨hYL c hc, ?_⟩) himg.symm
  · exact StepCubes.ballCells_lat _ _ c hc
  · exact ballCells_crd_X hn hn' hvd hsm hsm' hx₀in hx₀X hc
  · have := hreg c hc 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this

include hmM hn hn' hvd hsm hsm' hO2 hreg in
/-- **Every site of `Γ'_{n+1}` whose union is the image of `Y` is the image of a site of `Γ_{n+1}` with the union
`Y`.** -/
lemma ysite_pre (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (y' : Site (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k (G.n + 1)))
    (hy'Γ : RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1))
    (hy'Y : yUnion G.S' G.n y' = Y.image G.cellMap) :
    ∃ y : Site (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k (G.n + 1)),
      RetainedGauge.levelPoint G.S (G.n + 1) y ∈ G.S.Γ (G.n + 1) ∧ yUnion G.S G.n y = Y ∧
      MultiscaleAverages.up (hS G.S') G.S'.mT G.S'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y) := by
  have hk' : G.n + 1 ≤ G.S'.k := by have := G.hjk; rw [G.hk]; exact this
  set z' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k G.n) :=
    MultiscaleAverages.up (hS G.S') G.S'.mT G.S'.k G.n y' with hz'
  have hz'Y : StepCubes.ballCells (((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k G.n)
      (G.T'.ef (upN (hS G.T') G.T'.mT G.T'.k G.n z')) = Y.image G.cellMap := by
    rw [← hy'Y]; unfold yUnion; rw [levelPoint_succ G.S' hk' y']; rfl
  obtain ⟨z, hτz, hzX', hzY⟩ := site_pre hmM hn hn' hvd hsm hsm' Y hreg hYL z' hz'Y
  -- the site `y` from the correspondence of `Γ_{n+1}`
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hzX' 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this
  have hzX0 : upN (hS G.T) G.T.mT G.T.k G.n (ofs z 0) ∈ G.X := by rwa [GridMaps.ofs_zero]
  have hgc := G.gamma_corr (z := z) 0 hzX hzX0 (fun i => by simp; omega) (fun i => by simp; omega)
    (by rw [GridMaps.ofs_zero]; exact hO2 _ hzX)
  obtain ⟨y, hy1, hy2⟩ := hgc.2 ⟨y', by rw [show (0 : Fin 4 → ℤ) ∘ G.τ.σ.symm = 0 from rfl, GridMaps.ofs_zero, hτz], hy'Γ⟩
  rw [GridMaps.ofs_zero] at hy1
  have hyz : MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y = z := hy1
  refine ⟨y, hy2, ?_, by rw [hyz]; exact hτz.symm⟩
  unfold yUnion; rw [levelPoint_succ G.S G.hjk y]
  exact (congrArg (fun u => StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
    (G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n u))) hyz).trans hzY

include hsm hreg in
/-- The fine site of a site whose union is `Y` is deep in `X̂`. -/
lemma ysite_deep (y : Site (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k (G.n + 1))) (hyY : yUnion G.S G.n y = Y) :
    ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y)) w ∈ G.X := by
  refine ysite_X Y hreg hsm _ ?_
  rw [← hyY]; unfold yUnion; rw [levelPoint_succ G.S G.hjk y]; rfl

open Classical in
/-- **The sites of the gauge-fixing terms with the union `Y` and those with the union `cellMap '' Y`**: `y ↦ y'`,
`up y' = τ_n(up y)`. -/
def ySitesEquiv (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n)) :
    {y // y ∈ (Finset.univ.filter (fun y : Site (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k (G.n + 1)) =>
      RetainedGauge.levelPoint G.S (G.n + 1) y ∈ G.S.Γ (G.n + 1))).filter (fun y => yUnion G.S G.n y = Y)} ≃
    {y' // y' ∈ (Finset.univ.filter (fun y' : Site (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k (G.n + 1)) =>
      RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1))).filter
        (fun y' => yUnion G.S' G.n y' = Y.image G.cellMap)} :=
  Equiv.ofBijective
    (fun y => by
      have hy := Finset.mem_filter.1 y.2
      have hyΓ := (Finset.mem_filter.1 hy.1).2
      have hex := ysite_exists hsm hsm' hO2 Y hreg y.1 hyΓ hy.2
      exact ⟨hex.choose, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hex.choose_spec.2⟩,
        (ysite_union hmM hn hn' hvd hsm hsm' y.1 (ysite_deep hsm Y hreg y.1 hy.2) _ hex.choose_spec.1).trans
          (by rw [hy.2])⟩⟩)
    (by
      refine ⟨fun y₁ y₂ e => ?_, fun y' => ?_⟩
      · have e' := congrArg (fun u => MultiscaleAverages.up (hS G.S') G.S'.mT G.S'.k G.n u.1) e
        simp only at e'
        have hy₁ := Finset.mem_filter.1 y₁.2
        have hy₂ := Finset.mem_filter.1 y₂.2
        rw [(ysite_exists hsm hsm' hO2 Y hreg y₁.1 (Finset.mem_filter.1 hy₁.1).2 hy₁.2).choose_spec.1,
          (ysite_exists hsm hsm' hO2 Y hreg y₂.1 (Finset.mem_filter.1 hy₂.1).2 hy₂.2).choose_spec.1] at e'
        have d₁ := ysite_deep hsm Y hreg y₁.1 hy₁.2 0 (fun i => by simp)
        have d₂ := ysite_deep hsm Y hreg y₂.1 hy₂.2 0 (fun i => by simp)
        rw [GridMaps.ofs_zero] at d₁ d₂
        exact Subtype.ext (MultiscaleAverages.up_injective _ _ _ _ G.hjk (G.τn_inj d₁ d₂ e'))
      · have hy' := Finset.mem_filter.1 y'.2
        obtain ⟨y, hyΓ, hyY, hyy⟩ := ysite_pre hmM hn hn' hvd hsm hsm' hO2 Y hreg hYL y'.1
          (Finset.mem_filter.1 hy'.1).2 hy'.2
        refine ⟨⟨y, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hyΓ⟩, hyY⟩⟩, ?_⟩
        refine Subtype.ext (MultiscaleAverages.up_injective _ _ _ _ (by have := G.hjk; rw [G.hk]; exact this) ?_)
        exact (ysite_exists hsm hsm' hO2 Y hreg y hyΓ hyY).choose_spec.1.trans hyy.symm)

include hmM hn hn' hvd hsm hsm' hO2 hreg in
/-- **The image site under `ySitesEquiv`** lies over `τ_n(up y)`. -/
lemma ySitesEquiv_up (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n)) (y) :
    MultiscaleAverages.up (hS G.S') G.S'.mT G.S'.k G.n
      (ySitesEquiv hmM hn hn' hvd hsm hsm' hO2 Y hreg hYL y).1 =
        G.τn (MultiscaleAverages.up (hS G.S) G.S.mT G.S.k G.n y.1) := by
  have hy := Finset.mem_filter.1 y.2
  exact (ysite_exists hsm hsm' hO2 Y hreg y.1 (Finset.mem_filter.1 hy.1).2 hy.2).choose_spec.1

end WGrid

end GridMaps
end CoreLean
