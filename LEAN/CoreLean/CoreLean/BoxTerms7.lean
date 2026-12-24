module

public import CoreLean.BoxTerms6
public import CoreLean.NearDataGeom
public import CoreLean.NearZoneReal

@[expose] public section

/-! # `lem:box-terms`(iii): the bonds of `N_Z` and the data of `□^{∼4}`

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-terms`(iii), "the data of the larger box": "A bond of `N_Z` has an
end within the `ℓ^∞`-distance `½Ma_n + 2a_j + a₀` of `Z`, and the blocks of its ends lie within the distance
`½Ma_n + 5a_j ⩽ Ma_n` of `Z ⊂ □^{∼3}`, hence in `□^{∼4}`; so on `N_Z` the data `B` and `δB` are those of
Lemma `lem:box-data`(i) and (ii) for the set `□^{∼4}`".

Here: a bond `c` of `𝐁_j(□₀)` whose first end `y` is within `½Ma_n` of `Z⁺` (`nearBonds`) has `y` and its other end at
a distance of more than `½Ma_n − 3a_j`, resp. `½Ma_n − 4a_j`, from the complement of `□^{∼4}` (`near_ball_cube4`), which
exceeds `Ma_{n−1} > D_i` for every `i ⩽ n` (`minDepth_bound`); so both ends lie in the top domains `Ω_j(□₀)` and
`Ω_j(□^{∼4})`, `c` is a bond of the layer `j` of both sequences, and it is retained by both (`nz_cube4`). By
`boxB_congr_support` the data of `□₀` at `c` is then that of `□^{∼4}`. Also: `□^{∼4}` is a union of cubes of `π_{j−1}`,
the data vanishes off the retained bonds, and the derivative of a differentiable function into a product is the product
of the derivatives of its coordinates.
* `cube4_isCubeUnion_lower`, `boxB_not_retained`, `bend_eq_step`, `nz_cube4`, `fderiv_pi_apply`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **`□^{∼4}` is a union of cubes of `π_{j−1}`** for `1 ⩽ j ⩽ n + 1`. -/
theorem cube4_isCubeUnion_lower (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) (cube4 S n k) := by
  refine isCubeUnion_lower S (n := n) (by omega) (by omega) ?_
  obtain ⟨y, hy, e⟩ := isScaleCube_stepCube S n k
  unfold cube4
  rw [e]
  exact isCubeUnion_tildeIter S (isCubeUnion_scaleCube S (gridSide_pos S S.mM n) y hy) 4

/-- **The data vanishes off the retained bonds.** -/
lemma boxB_not_retained {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) (h A : Form1 N (SequenceAverages.N0 S)) (cb : LBond (zoneT S Q Z j hj))
    (hcb : cb ∉ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z))) :
    boxB Q Z j hj h A cb = 0 := by
  classical
  unfold boxB supportDeviation
  simp only [hcb, ↓reduceIte]

omit [NeZero N] in
lemma bend_eq_step (T : SeqDom) (i : ℕ) (y : Tor (ellT T.L T.mT)) (μ : Fin 4) :
    y + SequenceIndex.step T i μ = T.bend i y μ := by
  dsimp only [SeqDom.bend]
  congr 1
  funext ν
  simp [SequenceIndex.step, Pi.single_apply]

/-- **A bond of `N_Z` is a retained bond of the layer `j` of `□₀` and of `□^{∼4}`** (see the module documentation). -/
theorem nz_cube4 {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {Z : Set (Tor (ellT S.L S.mT))} (hZ3 : Z ⊆ cube3 S n k)
    (cb : LBond (zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))))
    (hcb : cb ∈ nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))) (zPlus S Z j)
      (gridSide S (S.L ^ S.mM) n / 2)) :
    cb.scale = j ∧
    cb ∈ retainedLayerBonds (zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      ((zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))).ef ''
        ((zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))).ef ⁻¹' cube0 S n k)) ∧
    ∃ hq : IsLayerBond (zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn))) cb.val,
      (⟨cb.val, hq⟩ : LBond (zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))) ∈
        retainedLayerBonds (zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
          ((zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn))).ef ''
            ((zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn))).ef ⁻¹' cube4 S n k)) := by
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hj : j ≤ S.k := hjn.trans hnk
  obtain ⟨⟨i, y, μ⟩, hk, hTL, hΩ, hout, hout'⟩ := cb
  obtain ⟨y₀, rfl⟩ : ∃ y₀ : Tor (ellT S.L S.mT), y₀ = y := ⟨y, rfl⟩
  obtain ⟨p, ⟨z, hz, hpz⟩, hyp⟩ := hcb
  have hyp' : dist y₀ p ≤ gridSide S (S.L ^ S.mM) n / 2 := hyp
  set s := gridSide S (S.L ^ S.mM) n with hsdef
  have hs := gridSide_pos S S.mM n
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  -- `s ⩾ 60a_j` and `Ma_{n−1} ⩽ s/3`
  have hn1 : 1 ≤ n := hj1.trans hjn
  obtain ⟨h60, hGn, -⟩ := gridSide_facts S Q hM hn1
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hgn1 := gridSide_pos S S.mM (n - 1)
  have h3 : 3 * gridSide S (S.L ^ S.mM) (n - 1) ≤ s := by rw [hsdef, hGn]; nlinarith only [hL3, hgn1]
  have hspn : sp S.L S.k j ≤ sp S.L S.k n := Lattices.SeqDom.sp_mono S hjn
  have h60' : 60 * sp S.L S.k n ≤ s := by
    rw [hsdef, show gridSide S (S.L ^ S.mM) n = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n from rfl]; push_cast
    exact mul_le_mul_of_nonneg_right h60 (Lattices.sp_pos (k := S.k) S.Lpos n).le
  -- the ends are deep in `□^{∼4}`
  have hyz : dist y₀ z ≤ s / 2 + 2 * sp S.L S.k j := by
    have := dist_triangle y₀ p z; linarith only [this, hyp', hpz]
  have hball := near_ball_cube4 S hn k (hZ3 hz) (p := y₀) (r := s / 2 - 3 * sp S.L S.k j)
    (by linarith only [hyz, hspj])
  have hdeep : ∀ w ∉ cube4 S n k, s / 2 - 3 * sp S.L S.k j < dist y₀ w := fun w hw => by
    by_contra hle; push Not at hle; exact hw (hball w (by rw [dist_comm]; exact hle))
  have hsc_le : i ≤ j := zone_scale_le Q (cube0 S n k) hj ⟨(i, y₀, μ), hk, hTL, hΩ, hout, hout'⟩
  have hbend : dist y₀ (S.bend i y₀ μ) ≤ sp S.L S.k j :=
    (Lattices.SeqDom.dist_bend S i y₀ μ).trans (Lattices.SeqDom.sp_mono S hsc_le)
  have hmd : ∀ i', 1 ≤ i' → i' ≤ n → ∀ x : Tor (ellT S.L S.mT), (∀ w ∉ cube4 S n k, s / 3 < dist x w) →
      x ∈ minimalDomain S Q.P.m₁ Q.mc (cube4 S n k) i' := fun i' hi1 hin x hx =>
    minimalDomain_deep S Q.P.m₁ Q.mc (cube4 S n k) i' hi1 x fun w hw => by
      have hb := minDepth_bound S Q.m₁_le hM (i := i') hi1 (show i' ≤ (n - 1) + 1 by omega)
      have hc := gridSide_pos S Q.mc i'
      have := hx w hw
      linarith only [hb, hc, this, h3]
  have hy4 : ∀ w ∉ cube4 S n k, s / 3 < dist y₀ w := fun w hw => by
    have := hdeep w hw; linarith only [this, hspj, hspn, h60']
  have hb4 : ∀ w ∉ cube4 S n k, s / 3 < dist (S.bend i y₀ μ) w := fun w hw => by
    have h1 := hdeep w hw
    have h2 := dist_triangle y₀ (S.bend i y₀ μ) w
    linarith only [h1, h2, hbend, hspj, hspn, h60']
  -- the scale is `j`
  have hi : i = j := by
    by_contra hne
    have hlt : i < j := lt_of_le_of_ne hsc_le hne
    have hΩ0 : (zoneT S Q (cube0 S n k) j hj).Ω (i + 1) = minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (i + 1) := by
      show (if i + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (i + 1) else ∅) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hmem : y₀ ∈ minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (i + 1) :=
      minimalDomain_deep S Q.P.m₁ Q.mc (cube0 S n k) (i + 1) (by omega) y₀ fun w hw => by
        have hw4 : w ∉ cube4 S n k := fun h => hw (cube4_sub_cube0 S hnk k h)
        have hb := minDepth_bound S Q.m₁_le hM (i := i + 1) (by omega) (show i + 1 ≤ (n - 1) + 1 by omega)
        have hc := gridSide_pos S Q.mc (i + 1)
        have := hy4 w hw4
        linarith only [hb, hc, this, h3]
    exact hout (by rw [hΩ0]; exact hmem)
  subst hi
  have hyin : y₀ ∈ cube4 S n k := hball y₀ (by rw [dist_self]; linarith only [hs, hspj, hspn, h60'])
  have hbin : S.bend i y₀ μ ∈ cube4 S n k :=
    hball _ (by rw [dist_comm]; linarith only [hbend, hs, hspj, hspn, h60'])
  refine ⟨rfl, ⟨mem_img_of_TL _ hTL (cube4_sub_cube0 S hnk k hyin),
    mem_img_of_TL _ (Lattices.SeqDom.bend_mem _ hTL μ) (cube4_sub_cube0 S hnk k hbin)⟩, ?_, ?_⟩
  · refine ⟨hk, hTL, Or.inl ?_, ?_, ?_⟩
    · show y₀ ∈ (if i ≤ i then minimalDomain S Q.P.m₁ Q.mc (cube4 S n k) i else ∅)
      rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
      exact hmd i hj1 hjn y₀ hy4
    · rw [zoneT_Ω_empty Q (cube4 S n k) hj (Nat.lt_succ_self i)]; exact fun h => h
    · rw [zoneT_Ω_empty Q (cube4 S n k) hj (Nat.lt_succ_self i)]; exact fun h => h
  · exact ⟨mem_img_of_TL _ hTL hyin, mem_img_of_TL _ (Lattices.SeqDom.bend_mem _ hTL μ) hbin⟩

/-- **The derivative of a coordinate**: for `f` differentiable at `x` into a finite product,
`Df(x)[v](i) = D(f(·)(i))(x)[v]`. -/
lemma fderiv_pi_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : E → ι → V} {x : E} (hf : DifferentiableAt ℂ f x)
    (v : E) (i : ι) : fderiv ℂ f x v i = fderiv ℂ (fun y => f y i) x v := by
  have h := (hasFDerivAt_pi'.1 hf.hasFDerivAt) i
  rw [h.fderiv]
  rfl

end RetainedSmallField
end CoreLean

end
