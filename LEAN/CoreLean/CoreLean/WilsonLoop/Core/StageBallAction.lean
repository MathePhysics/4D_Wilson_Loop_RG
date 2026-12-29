module

public import CoreLean.WilsonLoop.Core.PlaquetteBall
public import CoreLean.WilsonLoop.Core.PlaquetteTestAction
public import CoreLean.WilsonLoop.Core.StageNearPlaquettes

/-!
# The action of a ball about a large plaquette of a stage

Core (`BALABAN_CORE.tex`), `prop:operation-failures`, step (c) of the proof: a plaquette of a configuration of a stage with a large deviation, away from the old region and from the boundary of the component, is large on a ball about it, by `lem:plaquette-ball`, and the ball has an action
of at least `τ¹⁰/(2²⁷B⁸ε⁸)`. The radius of the ball is at most the unit of the layer, so that the ball does not meet the old region, and a cube of points in the ball suffices for the count.

* `IsPlaquetteBallConstants`: the constants of `lem:plaquette-ball`; `exists_isPlaquetteBallConstants`.
* `Label.IsSmallOld.mem_componentSupport_of_dinf_le`: the room about a point of a layer in the support of a component.
* `Label.IsSmallOld.ball_le_regionAction`: the action of the ball.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Lattices

variable {N : ℕ}

/-- **The constants of `lem:plaquette-ball`** (Core): the room `s`, the bound `c` of the regularity, and the constant `B` of the comparison, for the block size `L`. -/
def IsPlaquetteBallConstants [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (L s : ℕ) (c B : ℝ) : Prop :=
  0 < s ∧ 0 < c ∧ 0 < B ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), s * S.L ≤ R * S.L ^ e → ∀ {W : Finset (Site S.size)} {U : SupportField G W} {ε : ℝ}, 0 ≤ ε → ε ≤ c → U ∈ regularFields D W hG ε →
    ∀ {i : ℕ}, i ≤ S.k → ∀ {x : Site S.size}, x ∈ D.Ω i → (∀ y, dinf y x ≤ s * S.L ^ i → y ∈ W) → ∀ μ ν : Fin 4, ∀ τ : ℝ, τ = (S.spacing i / S.spacing 0) ^ 2 * plaqDev (U.extend 1) (x, μ, ν) → B * ε ^ 2 ≤ τ / 4 →
      ∀ x', (d1 x' x : ℝ) ≤ (τ / (4 * B * ε)) ^ 2 * (S.L : ℝ) ^ i → τ / 2 ≤ (S.spacing i / S.spacing 0) ^ 2 * plaqDev (U.extend 1) (x', μ, ν)

/-- The constants of `lem:plaquette-ball` exist. -/
theorem exists_isPlaquetteBallConstants [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ (s : ℕ) (c B : ℝ), IsPlaquetteBallConstants hG L s c B := by
  obtain ⟨s, c, B, hs, hc, hB, H⟩ := exists_plaquetteBall hG hL
  exact ⟨s, c, B, hs, hc, hB, fun hSL _ _ _ _ D hRM _ _ _ hε hεc hU _ hi _ hx hW μ ν ↦ (H hSL D hRM hε hεc hU hi hx hW μ ν).2⟩

/-- **A cube of points near a point**: `(q + 1)⁴` points within the distance `q`. -/
theorem exists_finset_dinf_le {m : ℕ} [NeZero m] (x : Site m) {q : ℕ} (hq : q < m) : ∃ T : Finset (Site m), #T = (q + 1) ^ 4 ∧ ∀ y ∈ T, dinf y x ≤ q := by
  classical
  have hlt : ∀ (v : Fin 4 → Fin (q + 1)) μ, (v μ : ℕ) ≤ q := fun v μ ↦ Nat.lt_succ_iff.1 (v μ).2
  let f : (Fin 4 → Fin (q + 1)) → Site m := fun v μ ↦ x μ + ((v μ : ℕ) : ZMod m)
  have hinj : Function.Injective f := fun v w h ↦ by
    funext μ
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (add_left_cancel (congrFun h μ))
    rw [Nat.mod_eq_of_lt ((hlt v μ).trans_lt hq), Nat.mod_eq_of_lt ((hlt w μ).trans_lt hq)] at h'
    exact Fin.ext h'
  refine ⟨univ.image f, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin], fun y hy ↦ ?_⟩
  obtain ⟨v, -, rfl⟩ := mem_image.1 hy
  refine Finset.sup_le fun μ _ ↦ ?_
  change cd (x μ + ((v μ : ℕ) : ZMod m) - x μ) ≤ q
  rw [add_sub_cancel_left, cd, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast_of_lt ((hlt v μ).trans_lt hq)]
  exact (min_le_left _ _).trans (hlt v μ)

namespace Label.IsSmallOld

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

include hX hL 𝔫 in
/-- **The room about a point of a layer** (Core, `prop:operation-failures`, step (c) of the proof): let `x ∈ X^{∼-1}` lie in the domain `Ω_i` of a stage, at a distance of at least `½MR_{h+1}a_{h+1}` from `W_h`. Then the points within the distance `sa_i` of `x` lie in `X`, not in `W_h`, and in the
support of the component, if `sL ≤ 27M_c`. -/
theorem mem_componentSupport_of_dinf_le {m : ℕ} (hm : m ≤ P.depth) {s : ℕ} (hs : s * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc) {i : ℕ} (hin : i ≤ n) {x : Site C.size} (hx : x ∈ ℓ.componentInterior X) (hxi : x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω i)
    (hfar : ∀ y ∈ ℓ.oldNbhd X (P.oldOrder n) 0, C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x y) {y : Site C.size} (hy : dinf y x ≤ s * C.L ^ i) :
    y ∈ (C.pi n ℓ.ord_le).unionSites X ∧ y ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧ y ∈ ℓ.componentSupport X := by
  have hL0 := C.L_pos
  have hpow : ∀ j, 0 < C.L ^ j := fun j ↦ pow_pos hL0 j
  have hR : ∀ j, 1 ≤ C.R j := fun j ↦ Nat.one_le_pow _ _ hL0
  -- `4s < M`
  have hs₁ : s ≤ C.L ^ 𝔫.cubeTest.eMc := by
    by_contra! h
    have h1 := Nat.mul_le_mul h.le hL
    have h2 := hpow 𝔫.cubeTest.eMc
    omega
  have hsM : 4 * s < C.M := by
    have h1 : C.L ^ (𝔫.cubeTest.eMc + 2) ≤ C.M := Nat.pow_le_pow_right hL0 𝔫.eMc_add_two_le
    have h2 : C.L ^ 𝔫.cubeTest.eMc * (28 * 28) ≤ C.L ^ (𝔫.cubeTest.eMc + 2) := by
      rw [pow_add, pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hL hL)
    have h3 := hpow 𝔫.cubeTest.eMc
    omega
  have hunit : ∀ {i j : ℕ}, i ≤ j → 4 * (s * C.L ^ i) < C.M * C.R j * C.L ^ j := fun {i j} hij ↦ by
    calc 4 * (s * C.L ^ i) = 4 * s * C.L ^ i := by ring
      _ < C.M * C.L ^ i := Nat.mul_lt_mul_of_pos_right hsM (hpow i)
      _ ≤ C.M * C.R j * C.L ^ j := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (hR j)) (Nat.pow_le_pow_right hL0 hij)
  have hyX : y ∈ (C.pi n ℓ.ord_le).unionSites X := by
    by_contra h
    have h1 := distGE_componentInterior X 1 x hx y (mem_compl.2 h)
    have h2 := hunit hin
    rw [dinf_comm] at h1
    omega
  have hyW : y ∉ ℓ.oldNbhd X (P.oldOrder n) 0 := fun hW ↦ by
    rcases le_or_gt i (P.oldOrder n + 1) with hi | hi
    · have h1 := hfar y hW
      have h2 := hunit hi
      rw [dinf_comm] at h1
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h1 : y ∉ (hX.stageLocalSeq hL 𝔫 m).Ω j := fun h ↦
        hX.notMem_stageLocalSeq_Ω_of_mem_oldNbhd hL 𝔫 hm (oldNbhd_mono (by norm_num) hW) (DomainSeq.Ω_anti _ (by omega) h)
      have h2 := (hX.stageLocalSeq hL 𝔫 m).sep j (by omega) (by have := ℓ.ord_le; change j < C.k; omega) y (mem_compl.2 h1) x hxi
      have h3 := Nat.mul_le_mul_right (C.L ^ j) hs
      have h4 : s * C.L ^ (j + 1) = s * C.L * C.L ^ j := by ring
      change 27 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ j + 1 ≤ dinf y x - 1 at h2
      omega
  exact ⟨hyX, hyW, hX.mem_componentSupport_of_notMem_oldNbhd hyX hyW⟩

open Classical in
include hX hL 𝔫 in
/-- **The action of the ball about a large plaquette** (Core, `prop:operation-failures`, step (c) of the proof): let `p` be a plaquette in `X^{∼-1}` whose first corner lies in the domain `Ω_i` of a stage, at a distance of at least `½MR_{h+1}a_{h+1}` from `W_h`, with
`(a_i/a₀)²|U(∂p) − 1| ≥ τ`, for a field `U ∈ 𝔘(ε)` on the support of the component. If `4Bε² ≤ τ ≤ 4Bε`, then the action of `U` on the plaquettes which are not near is at least `τ¹⁰/(2²⁷B⁸ε⁸)`. -/
theorem ball_le_regionAction [NeZero N] {hG : G.LieInput} {s : ℕ} {c B : ℝ} (hB : IsPlaquetteBallConstants hG C.L s c B) {m : ℕ} (hm : m ≤ P.depth) (hs : s * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc) {U : SupportField G (ℓ.componentSupport X)} {ε : ℝ} (hε : 0 < ε) (hεc : ε ≤ c)
    (hU : U ∈ regularFields (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) hG ε) {i : ℕ} (hin : i ≤ n) {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn (ℓ.componentInterior X)) (hpi : p.1 ∈ (hX.stageLocalSeq hL 𝔫 m).Ω i)
    (hfar : ∀ y ∈ ℓ.oldNbhd X (P.oldOrder n) 0, C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf p.1 y) {τ : ℝ} (hτ : τ ≤ (C.spacing i / C.spacing 0) ^ 2 * plaqDev (U.extend 1) p) (hτ₁ : B * ε ^ 2 ≤ τ / 4) (hτ₂ : τ ≤ 4 * B * ε) :
    τ ^ 10 / (2 ^ 27 * B ^ 8 * ε ^ 8) ≤ regionAction (fun _ ↦ 1) ((plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∉ ℓ.nearSites X P.toOperationParams) (U.extend 1).toConfig := by
  obtain ⟨hs0, -, hB0, H⟩ := hB
  obtain ⟨x, μ, ν⟩ := p
  obtain ⟨hμν, hcorn⟩ := mem_plaquettesIn.1 hp
  have hx := hcorn (mem_plaqCorners_self _ _ _)
  have hik : i ≤ C.k := hin.trans ℓ.ord_le
  change x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω i at hpi
  have hroom : ∀ {y : Site C.size}, dinf y x ≤ s * C.L ^ i → y ∈ (C.pi n ℓ.ord_le).unionSites X ∧ y ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧ y ∈ ℓ.componentSupport X := hX.mem_componentSupport_of_dinf_le hL 𝔫 hm hs hin hx hpi hfar
  have hτ0 : 0 < τ := by have : 0 < B * ε ^ 2 := by positivity
                         linarith only [this, hτ₁]
  have h4B : 0 < 4 * B * ε := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = C.L ^ i := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := ht ▸ Nat.one_le_pow _ _ C.L_pos
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hratio : C.spacing i / C.spacing 0 = t := by rw [C.toScales.spacing_div_spacing, ht]; norm_num
  -- the points of the ball
  obtain ⟨u, hu⟩ : ∃ u, u = τ / (4 * B * ε) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ div_pos hτ0 h4B
  have hu1 : u ≤ 1 := hu ▸ (div_le_one h4B).2 hτ₂
  obtain ⟨q, hq⟩ : ∃ q, q = ⌊u ^ 2 * t / 4⌋₊ := ⟨_, rfl⟩
  have hq₁ : (q : ℝ) ≤ u ^ 2 * t / 4 := hq ▸ Nat.floor_le (by positivity)
  have hq₂ : u ^ 2 * t / 4 ≤ q + 1 := hq ▸ (Nat.lt_floor_add_one _).le
  have hqt : 4 * q ≤ t := by
    have h1 : u ^ 2 * t ≤ 1 * t := mul_le_mul_of_nonneg_right (pow_le_one₀ hu0.le hu1) ht0.le
    have h2 : (4 * q : ℝ) ≤ t := by linarith only [h1, hq₁]
    exact_mod_cast h2
  have hsize := C.toScales.four_mul_pow_lt_size hik
  rw [← ht] at hsize
  obtain ⟨T, hTc, hT⟩ := exists_finset_dinf_le x (q := q) (by omega)
  have hst : t ≤ s * C.L ^ i := ht ▸ Nat.le_mul_of_pos_left _ hs0
  -- each of them is the first corner of a large plaquette
  have hdev : ∀ y ∈ T, (τ / (2 * t ^ 2)) ^ 2 / 2 ≤ (plaqDev (U.extend 1) (y, μ, ν) : ℝ) ^ 2 / 2 := fun y hy ↦ by
    have h1 : (d1 y x : ℝ) ≤ 4 * q := by exact_mod_cast (d1_le_four_dinf y x).trans (Nat.mul_le_mul_left 4 (hT y hy))
    have h2 : τ / (4 * B * ε) ≤ (C.spacing i / C.spacing 0) ^ 2 * plaqDev (U.extend 1) (x, μ, ν) / (4 * B * ε) := div_le_div_of_nonneg_right hτ h4B.le
    have h3 := H rfl (hX.stageLocalSeq hL 𝔫 m) hs hε.le hεc hU hik hpi (fun y hy ↦ (hroom hy).2.2) μ ν _ rfl (hτ₁.trans (div_le_div_of_nonneg_right hτ (by norm_num))) y (by
      refine (h1.trans (by linarith only [hq₁] : (4 * q : ℝ) ≤ u ^ 2 * t)).trans ?_
      rw [show (C.toScales.L : ℝ) ^ i = t by rw [ht]; push_cast; rfl]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0.le (hu.trans_le h2) 2) ht0.le)
    rw [hratio] at h3 hτ
    have h4 : τ / (2 * t ^ 2) ≤ plaqDev (U.extend 1) (y, μ, ν) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [h3, hτ]
    have := pow_le_pow_left₀ (by positivity) h4 2
    linarith only [this]
  have hmem : ∀ y ∈ T, ((y, μ, ν) : Site C.size × Fin 4 × Fin 4) ∈ (plaquettesIn (ℓ.componentSupport X)).filter fun p ↦ p.1 ∉ ℓ.nearSites X P.toOperationParams := fun y hy ↦ by
    have hyx := hT y hy
    have hy' := hroom (y := y) (by omega)
    refine mem_filter.2 ⟨mem_plaquettesIn.2 ⟨hμν, fun z hz ↦ (hroom ?_).2.2⟩, fun hnear ↦ ?_⟩
    · have h1 : dinf z y ≤ 1 := dinf_le_one_of_mem_plaqCorners hμν.ne hz (mem_plaqCorners_self _ _ _)
      have h2 := dinf_triangle z y x
      omega
    · rcases (mem_filter.1 hnear).2 with h | h
      · exact hy'.2.1 h
      · refine h (mem_wilsonInnerSites.2 ⟨hy'.1, fun z hz ↦ ?_⟩)
        change _ ≤ 2 * dinf y z
        have h1 : 1 * (C.M * C.R n * C.L ^ n) ≤ dinf x z - 1 := distGE_componentInterior X 1 x hx z hz
        have h2 := dinf_triangle x y z
        rw [dinf_comm x y] at h2
        have h3 : t ≤ C.M * C.R n * C.L ^ n := by
          rw [ht]
          exact (Nat.pow_le_pow_right C.L_pos hin).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))
        omega
  -- the sum
  rw [regionAction_eq_sum _ fun p hp ↦ (mem_plaquettesIn.1 (mem_filter.1 hp).1).1]
  have hinj : Set.InjOn (fun y : Site C.size ↦ ((y, μ, ν) : Site C.size × Fin 4 × Fin 4)) T := fun y _ y' _ h ↦ congrArg Prod.fst h
  calc τ ^ 10 / (2 ^ 27 * B ^ 8 * ε ^ 8) = (u ^ 2 * t / 4) ^ 4 * ((τ / (2 * t ^ 2)) ^ 2 / 2) := by rw [hu]; field_simp; ring
    _ ≤ ((q : ℝ) + 1) ^ 4 * ((τ / (2 * t ^ 2)) ^ 2 / 2) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq₂ 4) (by positivity)
    _ = ∑ y ∈ T, (τ / (2 * t ^ 2)) ^ 2 / 2 := by rw [sum_const, hTc, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ y ∈ T, (plaqDev (U.extend 1) (y, μ, ν) : ℝ) ^ 2 / 2 := sum_le_sum hdev
    _ = ∑ p ∈ T.image (fun y ↦ ((y, μ, ν) : Site C.size × Fin 4 × Fin 4)), (1 : ℝ) * ((plaqDev (U.extend 1) p : ℝ) ^ 2 / 2) := by rw [sum_image hinj]; simp only [one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hmem) fun _ _ _ ↦ by positivity

end Label.IsSmallOld

end CoreLean.WilsonLoop
