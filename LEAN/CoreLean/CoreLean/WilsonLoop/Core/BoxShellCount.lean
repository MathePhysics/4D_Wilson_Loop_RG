module

public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.LastTestsSupports
public import CoreLean.WilsonLoop.Core.PlaquetteSummation
public import CoreLean.WilsonLoop.Core.TwoMinimisersNear

/-!
# The count of the plaquettes of a treated component by layers

Step (0) of the proof of `prop:wilson-terms` in the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): the layers of the sequence `{Ω^X_i}` of the last stage
of the operation `𝐑` in the support of the weight `ζ = ζ_X (1 - ζ₁)` (`Label.boxShellActionWeight`)
have indices between the old order `h` and `n`, and each of them lies in a cube whose side is at
most `100 L M R_{h+1}` in the units of the layer.  So the sum over the plaquettes `p` of the support
of `(a₀/a_j)⁴`, `j` the layer of `p`, is at most `C (M R_{h+1})⁴ N`.  Every bound of a plaquette in
the proof is multiplied by this number.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.plaqCorners_subset_Ω_plaqMinLayer`: the corners of a plaquette lie
  in the domain of its layer (`DomainSeq.plaqMinLayer`, the least index of the layers of its
  corners).
* `CoreLean.WilsonLoop.DomainSeq.sum_abs_mul_plaqMinLayer_le`: the count of the plaquettes from the
  count of the sites (`DomainSeq.scaledSiteCount`).
* `CoreLean.WilsonLoop.CubeSystem.InCube.card_mul_le`: the sites of a set in a cube.
* In the namespace `CoreLean.WilsonLoop.Label.IsSmallOld`, for `D = {Ω^X_i}`
  (`IsSmallOld.stageLocalSeq` at the stage `N = P.depth`): `oldOrder_le_sc`, `sc_le` (the indices of
  the layers), `mem_reducedRegion_sc_succ` (the layer `i < n` lies in `Z''_{i+1}`),
  `scaledSiteCount_sdiff_oldNbhd_le` (the sites of `X^{∼-1} \ W_h`) and
  `sum_boxShellActionWeight_mul_le` (the plaquettes).

## Implementation notes

* The Core counts the points of `T^{(i)}` in the layer `i` and gets `(101 L M R)⁴`; the sites of
  `T^{(0)}` are counted here, and the constant is `(100 L M R)⁴`.
* The layer of a plaquette is the least index of its corners and can be one less than that of its
  base point, so the six plaquettes of a base point cost a factor `L⁴` (`eq:separation`).
* `R_{i+1} ≤ R_{h+1}` for `i ≥ h` follows from the field `CubeSystem.eR_succ_le`.

## References

* Core, `prop:wilson-terms`, step (0); `def:treated-components`, `lem:reduced-regions`,
  `lem:last-tests-supports`, `eq:reduced-domains`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

/-! ### The layer of a plaquette -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **The corners of a plaquette of the layer `j` lie in `Ω_j`** (Core, `prop:wilson-terms`, step
(0)), so that a bound in the units of the layers of the corners is one in the unit of `j`. -/
theorem plaqCorners_subset_Ω_plaqMinLayer (p : Site S.size × Fin 4 × Fin 4) :
    plaqCorners p.1 p.2.1 p.2.2 ⊆ D.Ω (D.plaqMinLayer p) := fun _ hc ↦
  (D.toDomSeq.mem_iff _ _).2 (D.plaqMinLayer_le_sc hc)

/-- **The count of the plaquettes by their layers from that of the sites** (Core,
`prop:wilson-terms`, step (0)): for a weight `|ζ| ≤ 1` which vanishes unless the base point of the
plaquette lies in `W`, `Σ_p |ζ(p)| (a₀/a_{j(p)})⁴ ≤ 6 L⁴ Σ_i N_i (a₀/a_i)⁴`, `j(p)` the layer of `p`
and `N_i` the number of the sites of the layer `i` in `W`. -/
theorem sum_abs_mul_plaqMinLayer_le [NeZero R] {Q : Finset (Site S.size × Fin 4 × Fin 4)}
    (hQ : ∀ p ∈ Q, p.2.1 < p.2.2) {ζ : Site S.size × Fin 4 × Fin 4 → ℝ}
    (hζ : ∀ p ∈ Q, |ζ p| ≤ 1) {W : Finset (Site S.size)} (hW : ∀ p ∈ Q, ζ p ≠ 0 → p.1 ∈ W) :
    ∑ p ∈ Q, |ζ p| * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 4 ≤
      6 * (S.L : ℝ) ^ 4 * D.scaledSiteCount W := by
  classical
  have hs (i : ℕ) : 0 ≤ S.spacing 0 / S.spacing i :=
    div_nonneg (S.spacing_pos _).le (S.spacing_pos _).le
  set f : Site S.size → ℝ := fun x ↦ (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4
  have hf (x) : 0 ≤ f x := pow_nonneg (hs _) _
  have hterm {p} (hp : p ∈ Q) :
      (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 4 ≤ (S.L : ℝ) ^ 4 * f p.1 :=
    D.spacing_div_plaqMinLayer_pow_le (hQ p hp).ne (mem_plaqCorners_self ..)
  calc ∑ p ∈ Q, |ζ p| * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 4
      = ∑ p ∈ Q with ζ p ≠ 0, |ζ p| * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 4 :=
        (sum_filter_of_ne fun p _ ↦ mt fun hp ↦ by rw [hp, abs_zero, zero_mul]).symm
    _ ≤ ∑ p ∈ Q with ζ p ≠ 0, (S.L : ℝ) ^ 4 * f p.1 := sum_le_sum fun p hp ↦
        (mul_le_of_le_one_left (pow_nonneg (hs _) _) (hζ p (mem_filter.1 hp).1)).trans
          (hterm (mem_filter.1 hp).1)
    _ = (S.L : ℝ) ^ 4 * ∑ p ∈ Q with ζ p ≠ 0, f p.1 := (mul_sum ..).symm
    _ ≤ (S.L : ℝ) ^ 4 * (6 * ∑ x ∈ W, f x) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_six_mul_sum_image_fst
          (fun p hp ↦ hQ p (mem_filter.1 hp).1) hf).trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.2 fun p hp ↦ ?_) fun x _ _ ↦ hf x) (by norm_num)
        exact hW p (mem_filter.1 hp).1 (mem_filter.1 hp).2
    _ = _ := by rw [D.scaledSiteCount_eq_sum]; ring

end DomainSeq

/-! ### The sites of a cube -/

namespace CubeSystem

variable {C : CubeSystem}

/-- The radii `R_j` do not increase. -/
theorem R_le_R {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.k) : C.R j ≤ C.R i := by
  refine Nat.pow_le_pow_right C.L_pos ?_
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (C.eR_succ_le j hj).trans (ih (by omega))

/-- A set in a cube of side `w M R_j a_j` has at most `(w M R_j L^j)⁴` sites. -/
theorem InCube.card_le {j w : ℕ} {A : Finset (Site C.size)} (h : C.InCube j w A) :
    #A ≤ (w * (C.M * C.R j * C.L ^ j)) ^ 4 := by
  obtain ⟨hj, c, hc⟩ := h
  have hbox : #(Cubes.box c fun _ ↦ w) ≤ w ^ 4 := by simpa using Cubes.card_box_le c fun _ ↦ w
  refine (card_le_card hc).trans ?_
  rw [CubeGrid.card_unionSites, C.r_side hj, mul_pow w]
  exact Nat.mul_le_mul_right _ hbox

/-- **The sites of a cube in the units of a layer** (Core, `prop:wilson-terms`, step (0)): a set in
a cube of side `w M R_j a_j` has at most `(w L M R_m)⁴ (a_i/a₀)⁴` sites for `m ≤ j ≤ i + 1`. -/
theorem InCube.card_mul_le {i j m w : ℕ} {A : Finset (Site C.size)} (h : C.InCube j w A)
    (hmj : m ≤ j) (hji : j ≤ i + 1) :
    (#A : ℝ) * (C.spacing 0 / C.spacing i) ^ 4 ≤ (w * (C.L * C.M * C.R m) : ℝ) ^ 4 := by
  have hj : j ≤ C.k := h.1
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hsp : (C.spacing 0 / C.spacing i : ℝ) = ((C.L : ℝ) ^ i)⁻¹ := by
    rw [Scales.spacing_div_spacing]
    simp
  have hcard : #A ≤ (w * (C.L * C.M * C.R m) * C.L ^ i) ^ 4 := by
    refine h.card_le.trans (Nat.pow_le_pow_left ?_ 4)
    calc w * (C.M * C.R j * C.L ^ j) ≤ w * (C.M * C.R m * C.L ^ (i + 1)) := by
          have := C.R_le_R hmj hj
          have := Nat.pow_le_pow_right C.L_pos hji
          gcongr
      _ = _ := by ring
  rw [hsp, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_pow]
  exact_mod_cast hcard

end CubeSystem

/-! ### The layers of the last stage -/

namespace Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- The layers of `{Ω^X_i}` have indices at most `n`. -/
theorem sc_le (x : Site C.size) : (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x ≤ n := by
  by_contra h
  have hx := (mem_sdiff.1 ((hX.stageLocalSeq hL 𝔫 P.depth).mem_sdiff_sc x)).1
  have := hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 _ hx
  rw [reducedΩ_of_gt (not_le.1 h)] at this
  exact notMem_empty _ this

variable {x : Site C.size}

/-- **In `X^{∼-1}` the layers of `{Ω^X_i}` are those of `{Ω''_i}`** (Core, `prop:wilson-terms`, step
(0)). -/
theorem mem_stageLocalSeq_depth_Ω_iff_mem_reducedΩ {i : ℕ} (hi : i ≤ n)
    (hx : x ∈ ℓ.componentInterior X) :
    x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i ↔ x ∈ ℓ.reducedΩ P.toOperationParams X i := by
  rw [hX.stageLocalSeq_depth_Ω hL 𝔫 hi, mem_inter, and_iff_left]
  exact componentInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hi hx

/-- **The layers in `X^{∼-1} \ W_h` have indices at least `h`** (Core, `prop:wilson-terms`, step
(0)): `X \ Ω_h` lies in `W_h`. -/
theorem oldOrder_le_sc (hx₁ : x ∈ ℓ.componentInterior X)
    (hx₂ : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0) :
    P.oldOrder n ≤ (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x := by
  refine ((hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.mem_iff x _).1 ?_
  refine (hX.mem_stageLocalSeq_depth_Ω_iff_mem_reducedΩ hL 𝔫 (P.oldOrder_le n) hx₁).2 ?_
  rw [reducedΩ_of_le_oldOrder le_rfl]
  by_contra h
  exact hx₂ (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨componentInterior_subset X hx₁, h⟩))

/-- **The layer `i < n` lies in `Z''_{i+1}`** in `X^{∼-1} \ W_h` (Core, `prop:wilson-terms`, step
(0), `eq:reduced-domains`). -/
theorem mem_reducedRegion_sc_succ
    (hx₁ : x ∈ ℓ.componentInterior X)
    (hx₂ : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0)
    (hlt : (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x < n) :
    x ∈ ℓ.reducedRegion P.toOperationParams X
      ((hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x + 1) := by
  by_contra h
  refine (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.not_mem_sc_succ x
    ((hX.mem_stageLocalSeq_depth_Ω_iff_mem_reducedΩ hL 𝔫 hlt hx₁).2 ?_)
  exact (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_succ_of_le (hX.oldOrder_le_sc hL 𝔫 hx₁ hx₂))
    (componentInterior_subset X hx₁)).2 h

/-- **The sites of a layer in `X^{∼-1} \ W_h`** (Core, `prop:wilson-terms`, step (0)):
`N_i (a₀/a_i)⁴ ≤ (100 L M R_{h+1})⁴`, `N_i` the number of the sites of the layer `i` in a set `T`
there. -/
theorem card_layer_sdiff_oldNbhd_mul_le {T : Finset (Site C.size)}
    (hT : T ⊆ ℓ.componentInterior X \ ℓ.oldNbhd X (P.oldOrder n) 0) (i : ℕ) :
    (#{x ∈ T |
        (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x = i} : ℝ) *
      (C.spacing 0 / C.spacing i) ^ 4 ≤
        (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  classical
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  set A := {x ∈ T |
    (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x = i} with hA
  rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨hx, hxi⟩ := mem_filter.1 hx
  obtain ⟨hx₁, hx₂⟩ := mem_sdiff.1 (hT hx)
  have hhi : P.oldOrder n ≤ i := hxi ▸ hX.oldOrder_le_sc hL 𝔫 hx₁ hx₂
  obtain ⟨j, hj, hji, hAj⟩ : ∃ j, P.oldOrder n + 1 ≤ j ∧ j ≤ i + 1 ∧ C.InCube j 100 A := by
    rcases (hxi ▸ hX.sc_le hL 𝔫 x : i ≤ n).lt_or_eq with hlt | heq
    · have hsub : A ⊆ ℓ.reducedRegion P.toOperationParams X (i + 1) := fun y hy ↦ by
        obtain ⟨hy, hyi⟩ := mem_filter.1 hy
        obtain ⟨hy₁, hy₂⟩ := mem_sdiff.1 (hT hy)
        have h := hX.mem_reducedRegion_sc_succ hL 𝔫 hy₁ hy₂ (hyi.trans_lt hlt)
        rwa [hyi] at h
      rcases lt_or_ge i (P.baseOrder C n) with hi | hi
      · refine ⟨i + 1, by omega, le_rfl, (hX.inCube_inter (i + 1) (by omega) hlt).mono ?_⟩
        rw [hX.Z_inter i hhi hlt]
        refine hsub.trans ?_
        rw [reducedRegion_of_le_baseOrder (by omega) hi hlt, Nat.succ_sub_one]
        exact oldNbhd_mono (by norm_num)
      · exact ⟨P.baseOrder C n + 1, by omega, by omega, hX.inCube_treatedBox.mono <| hsub.trans <|
          (hX.reducedRegion_mono (by omega) hlt).trans hX.reducedRegion_self_subset_treatedBox⟩
    · refine ⟨n, by omega, by omega, hX.inCube.mono fun y hy ↦ ?_⟩
      exact componentInterior_subset X (mem_sdiff.1 (hT (mem_filter.1 hy).1)).1
  exact_mod_cast hAj.card_mul_le hj hji

/-- **The count of the sites** (Core, `prop:wilson-terms`, step (0)):
`Σ_i N_i (a₀/a_i)⁴ ≤ 2 N (100 L M R_{h+1})⁴`, `N_i` the number of the sites of the layer `i` of
`{Ω^X_i}` in a subset `T` of `X^{∼-1} \ W_h`.  The set `X^{∼-1} \ W_h^{∼2}`, which contains the
support of `ζ`, is one. -/
theorem scaledSiteCount_sdiff_oldNbhd_le {T : Finset (Site C.size)}
    (hT : T ⊆ ℓ.componentInterior X \ ℓ.oldNbhd X (P.oldOrder n) 0) :
    (hX.stageLocalSeq hL 𝔫 P.depth).scaledSiteCount T ≤
      2 * P.depth * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  classical
  have hzero (i : ℕ) (hi : i ∉ Icc (P.oldOrder n) n) :
      (#{x ∈ T |
        (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x = i} : ℝ) *
      (C.spacing 0 / C.spacing i) ^ 4 = 0 := by
    have h : {x ∈ T |
        (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x = i} = ∅ := filter_eq_empty_iff.2 (by
      rintro x hx rfl
      obtain ⟨hx₁, hx₂⟩ := mem_sdiff.1 (hT hx)
      exact hi (mem_Icc.2 ⟨hX.oldOrder_le_sc hL 𝔫 hx₁ hx₂, hX.sc_le hL 𝔫 x⟩))
    rw [h, card_empty, Nat.cast_zero, zero_mul]
  have hsub : Icc (P.oldOrder n) n ⊆ range (C.k + 1) := fun i hi ↦
    mem_range.2 (Nat.lt_succ_of_le ((mem_Icc.1 hi).2.trans ℓ.ord_le))
  have hcard : #(Icc (P.oldOrder n) n) ≤ 2 * P.depth := by
    have := P.one_le_depth
    rw [Nat.card_Icc]
    unfold OperationParams.oldOrder
    omega
  rw [DomainSeq.scaledSiteCount, ← sum_subset hsub fun i _ hi ↦ hzero i hi]
  refine (sum_le_card_nsmul _ _ _
    fun i _ ↦ hX.card_layer_sdiff_oldNbhd_mul_le hL 𝔫 hT i).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast hcard

/-- **The count of the plaquettes** (Core, `prop:wilson-terms`, step (0)): the sum over the positive
plaquettes `p` of a set of sites of `ζ(p) (a₀/a_j)⁴`, `j` the layer of `p` in `{Ω^X_i}`, is at most
`12 N (100 L² M R_{h+1})⁴`, the Core's `C (M R)⁴ N`. -/
theorem sum_boxShellActionWeight_mul_le (W : Finset (Site C.size)) :
    ∑ p ∈ plaquettesIn W, |ℓ.boxShellActionWeight P.toOperationParams X p| *
      (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 4 ≤
        12 * P.depth * (100 * (C.L ^ 2 * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 := by
  refine ((hX.stageLocalSeq hL 𝔫 P.depth).sum_abs_mul_plaqMinLayer_le
    (fun p hp ↦ (mem_plaquettesIn.1 hp).1) (fun p _ ↦ ?_)
    (W := ℓ.boxShellRegion P.toOperationParams X) fun p hp h ↦ ?_).trans ?_
  · rw [abs_of_nonneg boxShellActionWeight_mem_Icc.1]
    exact boxShellActionWeight_mem_Icc.2
  · exact hX.plaqCorners_subset_boxShellRegion (mem_plaquettesIn.1 hp).1.ne h
      (mem_plaqCorners_self ..)
  · refine (mul_le_mul_of_nonneg_left (hX.scaledSiteCount_sdiff_oldNbhd_le hL 𝔫
      (sdiff_subset_sdiff Subset.rfl (oldNbhd_mono (Nat.zero_le 2))))
      (by positivity)).trans_eq (by ring)

end Label.IsSmallOld

end CoreLean.WilsonLoop
