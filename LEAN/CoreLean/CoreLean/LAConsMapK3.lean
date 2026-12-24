module

public import CoreLean.LACubeTQTransport
public import CoreLean.LAStepTerms
public import CoreLean.LACube0Map
public import CoreLean.LAK3Index
public import CoreLean.LAConsSurj
public import CoreLean.LASrcTransport

@[expose] public section

/-! # The constituents of the third kind under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: in the fourth term of `eq:potential-pair` the
constituents of the third kind are the good cubes `□` of the step with `□̂₀ ⊂ Y₀`, and they are carried with their
centres. The sum runs over `F3 Y₀` (`consK3top` with the centre in `Y₀`); a cube of it is deep (`deep_of_F3`: the
fine site of its corner lies in a cell of `Y₀`, `near_deep`), so `gidxMap` carries it to the image cube
(`consMap3`), a cube of the step of the second setting whose centres are the images of the centres
(`consMap3_cube`, `hatCells_cube0_map`). The map is injective on `F3 Y₀` (`gidxMap_inj`) and onto `F3' τ(Y₀)`: a cube of
`F3' τ(Y₀)` has a fine site with `ζ_□ ≠ 0` in `□'₀`, hence near a cell of `τ(Y₀)` and the image of a deep fine site
(`site_pre_Y`), and `gidx_pre` gives a deep cube carried to it, whose centres lie in `Y₀` since their images lie in
`τ(Y₀)` and they are good cells (`hatCells_cube0_good`, `cellMap_inj_good`). So the sums agree when the terms of
corresponding cubes do (`K3_sum_transport`).
* `F3`, `consMap3`, `deep_of_F3`, `hatCells_cube0_good`, `consMap3_cube`, `consMap3_fwd`, `consMap3_inj`,
  `consMap3_surj`, `e3`, `e3_val`, `K3_sum_transport`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RemainderLocal

/-- **The constituents of the third kind of the step with the centre in `Y`.** -/
def F3 (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)
    (hmn : S.mM + n ≤ (walkSeq S n mw hmw' hC).mT + (walkSeq S n mw hmw' hC).k)
    (Y : Finset (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))) : Finset (ConsIdx S n) :=
  (consK3top S n).filter fun i => consCc S n mw hmw' hC hmn i ⊆ Y

variable {G : WGrid}

/-- `2 ⩽ L^{m_M}` in both settings. -/
lemma two_le_pow_mM (hmM : G.S'.mM = G.S.mM) : 2 ≤ G.S.L ^ G.S.mM ∧ 2 ≤ G.S'.L ^ G.S'.mM := by
  have h80 : 80 * G.S.L ^ (G.mw + 1) ≤ G.S.L ^ G.S.mM := G.hMw
  have hL1 : 1 ≤ G.S.L ^ (G.mw + 1) := Nat.one_le_pow _ _ G.S.Lpos
  have h : 2 ≤ G.S.L ^ G.S.mM := by omega
  refine ⟨h, ?_⟩
  rw [hmM, show G.S'.L = G.S.L from G.hL]
  exact h

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)

include hmM hvd hdN hdN' hMs hMs' hsm hsm' in
/-- **The image of a constituent of the third kind**: the image cube for a deep cube (`gidxMap`); the constituents of
the first two kinds, which do not occur, go to a fixed one. -/
def consMap3 : ConsIdx G.S G.n → ConsIdx G.S' G.n
  | .inr x => (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' (some x)).elim (.inl (.pair 0 0, none)) Sum.inr
  | .inl _ => .inl (.pair 0 0, none)

include hmM hvd hdN hdN' hMs hMs' hsm hsm' in
lemma consMap3_inr {x : Σ m : Fin (G.n + 1), {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}}
    {y : Σ m : Fin (G.n + 1), {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}}
    (h : gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' (some x) = some y) :
    consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' (.inr x) = .inr y := by
  show (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' (some x)).elim _ _ = _
  rw [h]; rfl

include hab in
/-- **The fine site of the corner of a cube of the step with its centre in `Y` is deep** (see the module
documentation). -/
lemma deep_of_F3 {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
    (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y) :
    ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hPa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
  have hs : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hsp := stepSide_pos G.S G.n
  have hz : G.T.ef (crd G.T 0 (kPt G.S G.n k)) = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [hs] at hkL
    exact ef_crd_of_lat G.T hkL
  -- the corner lies in `□₀`
  have hzc0 : kPt G.S G.n k ∈ cube0 G.S G.n k := by
    rw [cube0_eq_cell G.S hmk k, cornerPt_eq_offset, mem_cell]
    refine (pi_norm_le_iff_of_nonneg (by linarith only [hsp])).2 fun ν => ?_
    simp only [Pi.sub_apply, sub_add_cancel_left, norm_neg]
    refine (norm_coe_le _).trans ?_
    rw [abs_of_nonneg (by linarith only [hsp])]
    linarith only [hsp]
  have hzc : G.T.ef (crd G.T 0 (kPt G.S G.n k)) ∈ cube0 G.S G.n k := by rw [hz]; exact hzc0
  -- so in a cell of `Y`
  obtain ⟨c, hc, -, hzc'⟩ := site_cell_of_hat hab hsub hzc
  refine near_deep (hR.lat c hc) (hR.deep c hc) ?_
  have hm := mem_cell.1 hzc'
  have hps : piSide (S := G.T) G.S.mM G.n = (P : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  rw [hps] at hm
  linarith only [hm, hPa]

include hab in
/-- **The centres of `□₀` are good cells** when the fine sites within `8L^{m_M+n}` of its corner lie in `X̂`. -/
lemma hatCells_cube0_good (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 8 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X) :
    ∀ c ∈ hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k), GoodCell (G := G) c := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  set z : Site (SequenceAverages.N0 G.T) := crd G.T 0 (kPt G.S G.n k) with hzdef
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hPa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
  have hs : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hz : G.T.ef z = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [hs] at hkL
    exact ef_crd_of_lat G.T hkL
  intro c hc
  obtain ⟨hcL, x, hxX, hxc⟩ := Finset.mem_filter.1 hc
  have hcL' := (lat_piSide_finite hab).mem_toFinset.1 hcL
  refine ⟨latPt_spec G.T hcL', ?_⟩
  -- the centre is within `a/2` of a fine site of `□₀`
  have h1 : ‖G.T.ef (crd G.T 0 c) - G.T.ef x‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T / 2 := by
    rw [latPt_spec G.T hcL', norm_sub_rev]
    have hm := mem_cell.1 hxc
    have hps : piSide (S := G.T) G.S.mM G.n = (P : ℝ) * SequenceAverages.a0 G.T := by
      rw [WalkFamilies.piSide_eq]; rfl
    rw [hps] at hm
    exact hm
  -- which is within `6s + s/2` of `z`
  set w0 : Tor (ellT G.T.L G.T.mT) := fun _ => ((stepSide G.S G.n / 2 : ℝ) : AddCircle (ellT G.T.L G.T.mT))
    with hw0
  have hsp := stepSide_pos G.S G.n
  have h0 : ‖w0‖ ≤ stepSide G.S G.n / 2 := (pi_norm_le_iff_of_nonneg (by linarith only [hsp])).2 fun μ =>
    (norm_coe_le _).trans (le_of_eq (abs_of_nonneg (by linarith only [hsp])))
  have hx' : ‖G.T.ef x - (G.T.ef z + w0)‖ ≤ 2 * (6 * stepSide G.S G.n) / 2 := by
    have e := cube0_eq_cell G.S hmk k
    rw [cornerPt_eq_offset, ← hz] at e
    have hx0 : G.T.ef x ∈ cube0 G.S G.n k := hxX
    rw [e] at hx0
    exact mem_cell.1 hx0
  have e2 : G.T.ef (crd G.T 0 c) - G.T.ef z =
      (G.T.ef (crd G.T 0 c) - G.T.ef x) + (G.T.ef x - (G.T.ef z + w0)) + w0 := by abel
  have t1 := norm_add_le ((G.T.ef (crd G.T 0 c) - G.T.ef x) + (G.T.ef x - (G.T.ef z + w0))) w0
  have t2 := norm_add_le (G.T.ef (crd G.T 0 c) - G.T.ef x) (G.T.ef x - (G.T.ef z + w0))
  have h8 : ‖G.T.ef (crd G.T 0 c) - G.T.ef z‖ ≤ ((8 * P : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [e2]
    push_cast
    rw [hs] at hx' h0
    linarith only [t1, t2, h1, hx', h0, hPa]
  obtain ⟨e, hw⟩ := fine_near G.T h8
  rw [e]
  exact hd _ fun ν => by have := hw ν; push_cast at this; exact this

include hmM hvd hdN hdN' hab hMs hMs' hsm hsm' in
/-- **The image of a deep cube of the step** is a constituent of the third kind of the second setting, with the images
of the centres as its centres. -/
lemma consMap3_cube (hn : 1 ≤ G.n) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (k : Fin 4 → Fin (stepQ G.S (Fin.last G.n))) (hk : IsGood G.S (Fin.last G.n) k)
    (hd : DeepCube G (Fin.last G.n) k) :
    consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' (.inr ⟨Fin.last G.n, ⟨k, hk⟩⟩) ∈ consK3top G.S' G.n ∧
      consCc G.S' G.n G.mw G.hmw' G.hC' hmn' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm'
        (.inr ⟨Fin.last G.n, ⟨k, hk⟩⟩)) =
        (consCc G.S G.n G.mw G.hmw G.hC hab (.inr ⟨Fin.last G.n, ⟨k, hk⟩⟩)).image G.cellMap := by
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hd' : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 9 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X := hd
  rw [consMap3_inr hmM hvd hdN hdN' hMs hMs' hsm hsm' (by simp only [gidxMap, dif_pos hd]; rfl)]
  refine ⟨mem_consK3top_iff hn (two_le_pow_mM hmM).2 _, ?_⟩
  have hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X := by
    have := hd' 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  exact hatCells_cube0_map hmM (m := G.n) hvd hdN hdN' hab hmn' rfl hmk hmk' k hkX
    (fun w hw => hd' w fun ν => (hw ν).trans (by linarith only [hP0]))
    (by linarith only [hsm, hP0]) (by linarith only [hsm', hP0])

include hmM hvd hdN hdN' hab hMs hMs' hsm hsm' in
/-- **A constituent of `F3 Y` is carried to one of `F3' τ(Y)`, with the images of its centres.** -/
theorem consMap3_fwd (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hR : YRegion G Y) {i : ConsIdx G.S G.n} (hi : i ∈ F3 G.S G.n G.mw G.hmw G.hC hab Y) :
    consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' i ∈ F3 G.S' G.n G.mw G.hmw' G.hC' hmn' (Y.image G.cellMap) ∧
      consCc G.S' G.n G.mw G.hmw' G.hC' hmn' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' i) =
        (consCc G.S G.n G.mw G.hmw G.hC hab i).image G.cellMap := by
  obtain ⟨hiK, hsub⟩ := Finset.mem_filter.1 hi
  have hn := one_le_of_mem_consK3top hiK
  obtain ⟨⟨k, hk⟩, rfl⟩ := mem_consK3top hiK
  have hd : DeepCube G (Fin.last G.n) k := by
    intro w hw
    have hw' : ∀ ν, |w ν| ≤ 9 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := hw
    have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
    exact deep_of_F3 hab hR k hsub w fun ν => (hw' ν).trans (by linarith only [hP0])
  obtain ⟨hK', hc⟩ := consMap3_cube hmM hvd hdN hdN' hab hMs hMs' hsm hsm' hn hmn' k hk hd
  refine ⟨Finset.mem_filter.2 ⟨hK', ?_⟩, hc⟩
  rw [hc]
  exact Finset.image_subset_image hsub

include hmM hvd hdN hdN' hab hMs hMs' hsm hsm' in
/-- **`consMap3` is injective on `F3 Y`.** -/
theorem consMap3_inj {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) {i₁ i₂ : ConsIdx G.S G.n}
    (h₁ : i₁ ∈ F3 G.S G.n G.mw G.hmw G.hC hab Y) (h₂ : i₂ ∈ F3 G.S G.n G.mw G.hmw G.hC hab Y)
    (e : consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' i₁ = consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' i₂) :
    i₁ = i₂ := by
  obtain ⟨hiK₁, hsub₁⟩ := Finset.mem_filter.1 h₁
  obtain ⟨hiK₂, hsub₂⟩ := Finset.mem_filter.1 h₂
  obtain ⟨⟨k₁, hk₁⟩, rfl⟩ := mem_consK3top hiK₁
  obtain ⟨⟨k₂, hk₂⟩, rfl⟩ := mem_consK3top hiK₂
  have hd₁ : DeepCube G (Fin.last G.n) k₁ := by
    intro w hw
    have hw' : ∀ ν, |w ν| ≤ 9 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := hw
    have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
    exact deep_of_F3 hab hR k₁ hsub₁ w fun ν => (hw' ν).trans (by linarith only [hP0])
  have hd₂ : DeepCube G (Fin.last G.n) k₂ := by
    intro w hw
    have hw' : ∀ ν, |w ν| ≤ 9 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := hw
    have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
    exact deep_of_F3 hab hR k₂ hsub₂ w fun ν => (hw' ν).trans (by linarith only [hP0])
  have hg₁ : gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' (some ⟨Fin.last G.n, ⟨k₁, hk₁⟩⟩) =
      some ⟨Fin.last G.n, ⟨_, isGood_imgIdx hmM hvd hdN hdN' hMs hMs' hsm hsm' _ k₁ hk₁ hd₁⟩⟩ := by
    simp only [gidxMap, dif_pos hd₁]
  have hg₂ : gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' (some ⟨Fin.last G.n, ⟨k₂, hk₂⟩⟩) =
      some ⟨Fin.last G.n, ⟨_, isGood_imgIdx hmM hvd hdN hdN' hMs hMs' hsm hsm' _ k₂ hk₂ hd₂⟩⟩ := by
    simp only [gidxMap, dif_pos hd₂]
  rw [consMap3_inr hmM hvd hdN hdN' hMs hMs' hsm hsm' hg₁, consMap3_inr hmM hvd hdN hdN' hMs hMs' hsm hsm' hg₂] at e
  have e' := Sum.inr_injective e
  have hdeep : ∀ (k : Fin 4 → Fin (stepQ G.S (Fin.last G.n))) (hk : IsGood G.S (Fin.last G.n) k),
      DeepCube G (Fin.last G.n) k → ∀ m k' hk', (some ⟨Fin.last G.n, ⟨k, hk⟩⟩ : GIdx G.S G.n) =
        some ⟨m, ⟨k', hk'⟩⟩ → DeepCube G m k' := by
    intro k hk hdk m k' hk' e0
    simp only [Option.some.injEq, Sigma.mk.inj_iff] at e0
    obtain ⟨rfl, he⟩ := e0
    have := congrArg Subtype.val (eq_of_heq he)
    subst this
    exact hdk
  have hinj := gidxMap_inj hmM hvd hdN hdN' hMs hMs' hsm hsm' (hdeep k₁ hk₁ hd₁) (hdeep k₂ hk₂ hd₂)
    (by rw [hg₁, hg₂, e'])
  rw [Option.some.injEq] at hinj
  rw [hinj]

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **`consMap3` maps `F3 Y` onto `F3' τ(Y)`** (see the module documentation). -/
theorem consMap3_surj (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) {i' : ConsIdx G.S' G.n}
    (hi' : i' ∈ F3 G.S' G.n G.mw G.hmw' G.hC' hmn' (Y.image G.cellMap)) :
    ∃ i ∈ F3 G.S G.n G.mw G.hmw G.hC hab Y, consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' i = i' := by
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hPa : (0 : ℝ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by positivity
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  obtain ⟨hiK', hsub'⟩ := Finset.mem_filter.1 hi'
  have hn := one_le_of_mem_consK3top hiK'
  obtain ⟨⟨k', hk'⟩, rfl⟩ := mem_consK3top hiK'
  -- a fine site where the function of the cube does not vanish
  have hK := hiK'
  unfold consK3top consK3 at hK
  obtain ⟨hK1, -⟩ := Finset.mem_filter.1 hK
  obtain ⟨x0, hx0, ex⟩ := Finset.mem_map.1 hK1
  obtain ⟨-, -, y', hy'⟩ := Finset.mem_filter.1 hx0
  have ex2 : (Sum.inr x0 : ConsIdx G.S' G.n) = Sum.inr ⟨Fin.last G.n, ⟨k', hk'⟩⟩ := ex
  have ex3 := Sum.inr_injective ex2
  subst ex3
  have hs' : scaleZeta G.S' G.n k' (G.S'.ef y') ≠ 0 := fun h0 => hy' (by
    show scaleZeta G.S' G.n k' (G.S'.ef y') * _ = 0
    rw [h0, zero_mul])
  -- it lies in `□'₀`
  have hs'' := stepSide_pos G.S' G.n
  have hy0 : G.S'.ef y' ∈ cube0 G.S' G.n k' := by
    have hnear : ∀ ν, ‖G.S'.ef y' ν - kPt G.S' G.n k' ν‖ ≤ 2 * stepSide G.S' G.n := near_of_scaleZeta_ne G.S' k' hs'
    rw [cube0_eq_cell G.S' hmk' k', cornerPt_eq_offset, mem_cell]
    refine (pi_norm_le_iff_of_nonneg (by linarith only [hs''])).2 fun ν => ?_
    simp only [Pi.sub_apply]
    have e : G.S'.ef y' ν - (kPt G.S' G.n k' ν + ((stepSide G.S' G.n / 2 : ℝ) : AddCircle (ellT G.S'.L G.S'.mT))) =
        (G.S'.ef y' ν - kPt G.S' G.n k' ν) - ((stepSide G.S' G.n / 2 : ℝ) : AddCircle (ellT G.S'.L G.S'.mT)) := by
      abel
    have t := norm_sub_le (G.S'.ef y' ν - kPt G.S' G.n k' ν)
      ((stepSide G.S' G.n / 2 : ℝ) : AddCircle (ellT G.S'.L G.S'.mT))
    have h3 := norm_coe_le (p := ellT G.S'.L G.S'.mT) (stepSide G.S' G.n / 2)
    rw [abs_of_nonneg (by linarith only [hs''])] at h3
    show ‖G.S'.ef y' ν - (kPt G.S' G.n k' ν + ((stepSide G.S' G.n / 2 : ℝ) : AddCircle (ellT G.S'.L G.S'.mT)))‖ ≤ _
    rw [e]
    linarith only [t, h3, hnear ν, hs'']
  -- so in a cell of `τ(Y)`
  obtain ⟨c', hc', -, hyc'⟩ := site_cell_of_hat_gen G.S' G.n G.mw G.hmw' G.hC' hmn' hsub' hy0
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
  have hps' : piSide (S := G.T') G.S'.mM G.n = ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [hmM, piSide_corr, WalkFamilies.piSide_eq]; rfl
  have hnear' : ‖G.T'.ef y' - G.cellMap c‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2 := by
    have hm := mem_cell.1 hyc'
    rw [hps'] at hm
    exact hm
  -- the preimage of the site is deep
  obtain ⟨x, hxX, hτx, hxc⟩ := site_pre_Y hR hsm hsm' hc hnear'
  have hxdeep := near_deep (hR.lat c hc) (hR.deep c hc) (show ‖G.T.ef x - c‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T by
    linarith only [hxc, hPa])
  obtain ⟨i, hideep, hmap, -⟩ := gidx_pre hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hxdeep
    (some ⟨Fin.last G.n, ⟨k', hk'⟩⟩) (by rw [hτx]; exact hy')
  rcases i with _ | ⟨m, ⟨k, hk⟩⟩
  · exact absurd hmap (by simp [gidxMap])
  have hd : DeepCube G m k := hideep m k hk rfl
  have hmap0 := hmap
  simp only [gidxMap, dif_pos hd, Option.some.injEq, Sigma.mk.inj_iff] at hmap
  obtain ⟨rfl, -⟩ := hmap
  refine ⟨.inr ⟨Fin.last G.n, ⟨k, hk⟩⟩, Finset.mem_filter.2 ⟨mem_consK3top_iff hn (two_le_pow_mM hmM).1 _, ?_⟩,
    consMap3_inr hmM hvd hdN hdN' hMs hMs' hsm hsm' hmap0⟩
  -- the centres lie in `Y`: their images lie in `τ(Y)` and they are good cells
  obtain ⟨-, hcc⟩ := consMap3_cube hmM hvd hdN hdN' hab hMs hMs' hsm hsm' hn hmn' k hk hd
  rw [consMap3_inr hmM hvd hdN hdN' hMs hMs' hsm hsm' hmap0] at hcc
  have hd9 : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 9 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X := hd
  have hgood := hatCells_cube0_good hab k (fun w hw => hd9 w fun ν => (hw ν).trans (by linarith only [hP0]))
  intro d hd'
  have himg : G.cellMap d ∈ Y.image G.cellMap := hsub' (by rw [hcc]; exact Finset.mem_image_of_mem _ hd')
  obtain ⟨cY, hcY, ecY⟩ := Finset.mem_image.1 himg
  have hYg : GoodCell (G := G) cY := by
    refine ⟨latPt_spec G.T (hR.lat cY hcY), ?_⟩
    have := hR.deep cY hcY 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  rw [← cellMap_inj_good hYg (hgood d hd') ecY]
  exact hcY

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **The constituents of the third kind with centres in `Y` and those with centres in `τ(Y)` correspond.** -/
def e3 (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hR : YRegion G Y) :
    {i // i ∈ F3 G.S G.n G.mw G.hmw G.hC hab Y} ≃
      {i' // i' ∈ F3 G.S' G.n G.mw G.hmw' G.hC' hmn' (Y.image G.cellMap)} :=
  Equiv.ofBijective
    (fun i => ⟨consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' i.1,
      (consMap3_fwd hmM hvd hdN hdN' hab hMs hMs' hsm hsm' hmn' hR i.2).1⟩)
    ⟨fun i₁ i₂ e => Subtype.ext (consMap3_inj hmM hvd hdN hdN' hab hMs hMs' hsm hsm' hR i₁.2 i₂.2
        (congrArg Subtype.val e)),
      fun i' => by
        obtain ⟨i, hi, e⟩ := consMap3_surj hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hmn' hR i'.2
        exact ⟨⟨i, hi⟩, Subtype.ext e⟩⟩

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **The sums of the constituents of the third kind agree** (see the module documentation). -/
theorem K3_sum_transport {M : Type*} [AddCommMonoid M] (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (t : ConsIdx G.S G.n → Finset (Tor (ellT G.T.L G.T.mT)) → M)
    (t' : ConsIdx G.S' G.n → Finset (Tor (ellT G.T'.L G.T'.mT)) → M)
    (h₃ : ∀ i ∈ F3 G.S G.n G.mw G.hmw G.hC hab Y,
      t' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' i)
          (Y.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hab i).image G.cellMap) =
        t i (Y \ consCc G.S G.n G.mw G.hmw G.hC hab i)) :
    ∑ i' ∈ F3 G.S' G.n G.mw G.hmw' G.hC' hmn' (Y.image G.cellMap),
        t' i' (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' i') =
      ∑ i ∈ F3 G.S G.n G.mw G.hmw G.hC hab Y, t i (Y \ consCc G.S G.n G.mw G.hmw G.hC hab i) := by
  refine sum_filter_equiv _ _ _ _ (e3 hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hmn' hR) fun i => ?_
  show t' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' i.1)
      (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' i.1)) = _
  rw [(consMap3_fwd hmM hvd hdN hdN' hab hMs hMs' hsm hsm' hmn' hR i.2).2]
  exact h₃ i.1 i.2

end WGrid
end GridMaps
end CoreLean
