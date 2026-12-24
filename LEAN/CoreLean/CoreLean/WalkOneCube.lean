module

public import CoreLean.WalkFamilies

@[expose] public section

/-! # Families of walk terms with one cube

BALABAN_CORE.tex, `lem:one-cube` (l. 10013), for the walks `(□)` of one cube with the radius `0`: an operator `𝒯_□` whose
output vanishes off `□̃⁴`, which reads its input on `□̃⁴`, and whose block norms on `□̃⁴` are at most `ba_y^p` times every
upper bound of the block norms of the input on `□̃⁴`, satisfies (W1) with the number `e^{δD}b`, `D` bounding the distance
of the walk on `□̃⁴` (`oneCube_bound`); one index per cube gives (W3) (`oneCube_family`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The first and the last cube of the walk `(□, 0)`. -/
lemma first_last_single {ω : RWalk hD RW} {q : Cube S hM hR} (hω : ω.cubes = [(q, 0)]) :
    ω.first = (q, 0) ∧ ω.last = (q, 0) := by
  constructor
  · unfold RWalk.first; simp only [hω, List.head_cons]
  · unfold RWalk.last; simp only [hω, List.getLast_singleton]

/-- `X((□, 0)) = □̃⁹`. -/
lemma X_single {ω : RWalk hD RW} {q : Cube S hM hR} (hω : ω.cubes = [(q, 0)]) : ω.X = enl q 9 := by
  unfold RWalk.X
  simp only [hω, List.mem_singleton]
  ext x
  simp

open Classical in
/-- **The bound (W1) of one cube**: a supremum bound over `𝐁 ∩ □̃⁴` gives the sum with the decay `e^{-δd_ω}` at the price
`e^{δD}`, `D` bounding `d_ω` on `□̃⁴`. -/
lemma oneCube_bound {M₀ : WalkLocal.Bp S → ℝ} (hM0 : ∀ y, 0 ≤ M₀ y) {Q : Set (Site (SequenceAverages.N0 S))}
    {dw : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → ℝ} {Dm δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ y y' : WalkLocal.Bp S, y.1 ∈ Q → y'.1 ∈ Q → dw y.1 y'.1 ≤ Dm) {y : WalkLocal.Bp S} (hy : y.1 ∈ Q)
    {t c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ M, (∀ y' : WalkLocal.Bp S, y'.1 ∈ Q → M₀ y' ≤ M) → t ≤ c * M) :
    t ≤ Real.exp (δ * Dm) * c *
      ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ Q), Real.exp (-(δ * dw y.1 y'.1)) * M₀ y' := by
  have key : ∀ y' : WalkLocal.Bp S, y'.1 ∈ Q →
      M₀ y' ≤ Real.exp (δ * Dm) * ∑ z ∈ Finset.univ.filter (fun z : WalkLocal.Bp S => z.1 ∈ Q),
        Real.exp (-(δ * dw y.1 z.1)) * M₀ z := fun y' hy' => by
    have h1 : Real.exp (-(δ * dw y.1 y'.1)) * M₀ y' ≤ ∑ z ∈ Finset.univ.filter (fun z : WalkLocal.Bp S => z.1 ∈ Q),
        Real.exp (-(δ * dw y.1 z.1)) * M₀ z :=
      Finset.single_le_sum (f := fun z : WalkLocal.Bp S => Real.exp (-(δ * dw y.1 z.1)) * M₀ z)
        (fun z _ => mul_nonneg (Real.exp_pos _).le (hM0 z)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy'⟩)
    have h2 : M₀ y' ≤ Real.exp (δ * Dm) * (Real.exp (-(δ * dw y.1 y'.1)) * M₀ y') := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 0 ≤ δ * Dm + -(δ * dw y.1 y'.1) := by
        have := mul_le_mul_of_nonneg_left (hd y y' hy hy') hδ
        linarith
      calc M₀ y' = 1 * M₀ y' := (one_mul _).symm
        _ ≤ Real.exp (δ * Dm + -(δ * dw y.1 y'.1)) * M₀ y' :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp this) (hM0 y')
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  calc t ≤ c * (Real.exp (δ * Dm) * ∑ z ∈ Finset.univ.filter (fun z : WalkLocal.Bp S => z.1 ∈ Q),
        Real.exp (-(δ * dw y.1 z.1)) * M₀ z) := ht _ key
    _ = _ := by ring

open Classical in
/-- **A family of walk terms with one cube** (`lem:one-cube` for the walks `(□)`): indices `ι` with cubes `□(ι)`, one
index per cube, the walks `(□(ι), 0)`; (W1) from the locality in the input on `□̃⁴`, the vanishing off `□̃⁴`, and a
supremum bound `[K_ιf]_y ≤ b a_y^p sup_{y' ∈ □̃⁴}[f]_{y'}` on `□̃⁴`, with `d_ω ≤ D` on `□̃⁴`; (W2) as hypotheses; the
family has the constants `(e^{δD}b, p, δ)`. -/
theorem oneCube_family {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (κ₁ : ObjKind (S := S) E₁) (κ₂ : ObjKind (S := S) E₂)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {I : Type*} (cube : I → Cube S hM hR)
    (hinj : Function.Injective cube) (ω : I → RWalk hD RW) (hω : ∀ ι, (ω ι).cubes = [(cube ι, 0)])
    (K : I → Quad S N → E₁ →L[ℂ] E₂) {b : ℝ} (hb : 0 ≤ b) (p : ℤ) {δ Dm : ℝ} (hδ : 0 ≤ δ)
    (hn : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (hd : ∀ ι (y y' : WalkLocal.Bp S), y.1 ∈ enl (cube ι) 4 → y'.1 ∈ enl (cube ι) 4 → (ω ι).dist y.1 y'.1 ≤ Dm)
    (hreads : ∀ ι Φ, Admissible hD RW 𝔔 (enl (cube ι) 9) Φ → ∀ f, K ι Φ f = K ι Φ (κ₁.rest (enl (cube ι) 4) f))
    (hvan : ∀ ι Φ, Admissible hD RW 𝔔 (enl (cube ι) 9) Φ → ∀ f (y : WalkLocal.Bp S),
      y.1 ∉ enl (cube ι) 4 → κ₂.blk Φ.U (K ι Φ f) y = 0)
    (hbound : ∀ ι Φ, Admissible hD RW 𝔔 (enl (cube ι) 9) Φ → ∀ f (y : WalkLocal.Bp S), y.1 ∈ enl (cube ι) 4 →
      ∀ M, (∀ y' : WalkLocal.Bp S, y'.1 ∈ enl (cube ι) 4 → κ₁.blk Φ.U f y' ≤ M) →
        κ₂.blk Φ.U (K ι Φ f) y ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p * M)
    (hloc : ∀ ι Φ Φ', Φ.EqOn Φ' (enl (cube ι) 9) → K ι Φ = K ι Φ')
    (hholo : ∀ ι (U : Config N (SequenceAverages.N0 S)) v, Admissible hD RW 𝔔 (enl (cube ι) 9) (Quad.move U v) →
      AnalyticAt ℂ (fun v' => K ι (Quad.move U v')) v)
    (hcov : ∀ ι Φ (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.complexified) →
      Admissible hD RW 𝔔 (enl (cube ι) 9) Φ →
      Admissible hD RW 𝔔 (enl (cube ι) 9) (Φ.gauge u) → ∀ f, K ι (Φ.gauge u) (κ₁.act u f) = κ₂.act u (K ι Φ f)) :
    IsWalkFamily G κ₁ κ₂ 𝔔 (Real.exp (δ * Dm) * b) p δ ω (fun _ => Real.exp (δ * Dm) * b) K := by
  have hfl := fun ι => first_last_single (hω ι)
  have hX := fun ι => X_single (hω ι)
  refine ⟨fun _ => mul_nonneg (Real.exp_pos _).le hb, fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ hΦ f y hy => ?_, fun ι Φ Φ' h => hloc ι Φ Φ' (by rw [← hX ι]; exact h),
    fun ι U v _ _ _ φ _ hΦ => holo_of_analyticAt (hholo ι U v (by rw [← hX ι]; exact hΦ)) φ,
    fun ι Φ u hu hΦ hΦ' f => hcov ι Φ u hu (by rw [← hX ι]; exact hΦ) (by rw [← hX ι]; exact hΦ') f, ?_⟩
  · rw [(hfl ι).2]
    exact hreads ι Φ (by rw [← hX ι]; exact hΦ) f
  · rw [(hfl ι).1] at hy
    exact hvan ι Φ (by rw [← hX ι]; exact hΦ) f y hy
  · rw [(hfl ι).1] at hy
    rw [(hfl ι).2]
    have hc : 0 ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p :=
      mul_nonneg hb (zpow_pos (WalkLocal.vectorBlockSpacing_pos S y.1) p).le
    have := oneCube_bound (M₀ := κ₁.blk Φ.U f) (hn Φ.U f) (Q := enl (cube ι) 4) hδ (hd ι) hy hc
      (hbound ι Φ (by rw [← hX ι]; exact hΦ) f y hy)
    calc κ₂.blk Φ.U (K ι Φ f) y ≤ _ := this
      _ = _ := by ring
  · intro q r s hs
    by_cases hne : s.Nonempty
    · obtain ⟨ι₀, hι₀⟩ := hne
      have hsub : s ⊆ {ι₀} := fun ι hι => by
        have h1 := hs ι hι
        have h2 := hs ι₀ hι₀
        rw [(hfl ι).1] at h1
        rw [(hfl ι₀).1] at h2
        exact Finset.mem_singleton.2 (hinj ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm))
      calc ∑ ι ∈ s, Real.exp (δ * Dm) * b ≤ ∑ ι ∈ ({ι₀} : Finset I), Real.exp (δ * Dm) * b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (Real.exp_pos _).le hb
        _ = Real.exp (δ * Dm) * b := Finset.sum_singleton _ _
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact mul_nonneg (Real.exp_pos _).le hb

open Classical in
/-- **A family of walk terms with one cube, bounded by the neighbouring points**: as `oneCube_family`, with the bound
`[K_ιf]_y ≤ b a_y^p M` whenever `M` bounds `[f]_{y'}` at the points `y' ∈ □̃⁴` with `d_ω(y, y') ≤ D₀`; the constants are
`(e^{δD₀}b, p, δ)`. -/
theorem oneCube_family_near {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (κ₁ : ObjKind (S := S) E₁) (κ₂ : ObjKind (S := S) E₂)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {I : Type*} (cube : I → Cube S hM hR)
    (hinj : Function.Injective cube) (ω : I → RWalk hD RW) (hω : ∀ ι, (ω ι).cubes = [(cube ι, 0)])
    (K : I → Quad S N → E₁ →L[ℂ] E₂) {b : ℝ} (hb : 0 ≤ b) (p : ℤ) {δ D₀ : ℝ} (hδ : 0 ≤ δ)
    (hn : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (hreads : ∀ ι Φ, Admissible hD RW 𝔔 (enl (cube ι) 9) Φ → ∀ f, K ι Φ f = K ι Φ (κ₁.rest (enl (cube ι) 4) f))
    (hvan : ∀ ι Φ, Admissible hD RW 𝔔 (enl (cube ι) 9) Φ → ∀ f (y : WalkLocal.Bp S),
      y.1 ∉ enl (cube ι) 4 → κ₂.blk Φ.U (K ι Φ f) y = 0)
    (hbound : ∀ ι Φ, Admissible hD RW 𝔔 (enl (cube ι) 9) Φ → ∀ f (y : WalkLocal.Bp S), y.1 ∈ enl (cube ι) 4 →
      ∀ M, (∀ y' : WalkLocal.Bp S, y'.1 ∈ enl (cube ι) 4 → (ω ι).dist y.1 y'.1 ≤ D₀ → κ₁.blk Φ.U f y' ≤ M) →
        κ₂.blk Φ.U (K ι Φ f) y ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p * M)
    (hloc : ∀ ι Φ Φ', Φ.EqOn Φ' (enl (cube ι) 9) → K ι Φ = K ι Φ')
    (hholo : ∀ ι (U : Config N (SequenceAverages.N0 S)) v, Admissible hD RW 𝔔 (enl (cube ι) 9) (Quad.move U v) →
      AnalyticAt ℂ (fun v' => K ι (Quad.move U v')) v)
    (hcov : ∀ ι Φ (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.complexified) →
      Admissible hD RW 𝔔 (enl (cube ι) 9) Φ →
      Admissible hD RW 𝔔 (enl (cube ι) 9) (Φ.gauge u) → ∀ f, K ι (Φ.gauge u) (κ₁.act u f) = κ₂.act u (K ι Φ f)) :
    IsWalkFamily G κ₁ κ₂ 𝔔 (Real.exp (δ * D₀) * b) p δ ω (fun _ => Real.exp (δ * D₀) * b) K := by
  have hfl := fun ι => first_last_single (hω ι)
  have hX := fun ι => X_single (hω ι)
  refine ⟨fun _ => mul_nonneg (Real.exp_pos _).le hb, fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ hΦ f y hy => ?_, fun ι Φ Φ' h => hloc ι Φ Φ' (by rw [← hX ι]; exact h),
    fun ι U v _ _ _ φ _ hΦ => holo_of_analyticAt (hholo ι U v (by rw [← hX ι]; exact hΦ)) φ,
    fun ι Φ u hu hΦ hΦ' f => hcov ι Φ u hu (by rw [← hX ι]; exact hΦ) (by rw [← hX ι]; exact hΦ') f, ?_⟩
  · rw [(hfl ι).2]
    exact hreads ι Φ (by rw [← hX ι]; exact hΦ) f
  · rw [(hfl ι).1] at hy
    exact hvan ι Φ (by rw [← hX ι]; exact hΦ) f y hy
  · rw [(hfl ι).1] at hy
    rw [(hfl ι).2]
    have hc : 0 ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p :=
      mul_nonneg hb (zpow_pos (WalkLocal.vectorBlockSpacing_pos S y.1) p).le
    set Ssum := ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (cube ι, 0).1 ((cube ι, 0).2 + 4)),
      Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y' with hSsum
    refine (hbound ι Φ (by rw [← hX ι]; exact hΦ) f y hy (Real.exp (δ * D₀) * Ssum) fun y' hy' hd => ?_).trans
      (le_of_eq (by ring))
    have h1 : Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y' ≤ Ssum :=
      Finset.single_le_sum (f := fun y' : WalkLocal.Bp S => Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y')
        (fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _ _)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy'⟩)
    have h2 : κ₁.blk Φ.U f y' ≤ Real.exp (δ * D₀) * (Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y') := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 0 ≤ δ * D₀ + -(δ * (ω ι).dist y.1 y'.1) := by
        have := mul_le_mul_of_nonneg_left hd hδ
        linarith
      calc κ₁.blk Φ.U f y' = 1 * κ₁.blk Φ.U f y' := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_le_exp this) (hn _ _ _)
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  · intro q r s hs
    by_cases hne : s.Nonempty
    · obtain ⟨ι₀, hι₀⟩ := hne
      have hsub : s ⊆ {ι₀} := fun ι hι => by
        have h1 := hs ι hι
        have h2 := hs ι₀ hι₀
        rw [(hfl ι).1] at h1
        rw [(hfl ι₀).1] at h2
        exact Finset.mem_singleton.2 (hinj ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm))
      calc ∑ ι ∈ s, Real.exp (δ * D₀) * b ≤ ∑ ι ∈ ({ι₀} : Finset I), Real.exp (δ * D₀) * b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (Real.exp_pos _).le hb
        _ = Real.exp (δ * D₀) * b := Finset.sum_singleton _ _
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact mul_nonneg (Real.exp_pos _).le hb

/-- **`d_ω(y, y) = 0` on the walk `(□, 0)`** for `y ∈ □̃⁹` (the path through `y` itself). -/
lemma dist_single_self {ω : RWalk hD RW} {q : Cube S hM hR} (hω : ω.cubes = [(q, 0)])
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ enl q 9) : ω.dist y y ≤ 0 := by
  obtain ⟨cubes, hne, hmem, hchain⟩ := ω
  simp only at hω
  subst hω
  unfold RWalk.dist
  refine csInf_le ⟨0, fun d hd => ?_⟩ ⟨fun _ => y, fun l => ?_, Nat.one_pos, ?_⟩
  · obtain ⟨z, -, hl, rfl⟩ := hd
    refine add_nonneg (add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg
  · have hl : l = ⟨0, Nat.one_pos⟩ := Fin.ext (by
      have h : (l : ℕ) < 1 := l.isLt
      show (l : ℕ) = 0; omega)
    subst hl
    exact hy
  · simp [S.dF_self]

/-- **`d_ω(y, y') ≤ d(y, y')` on the walk `(□, 0)`** for `y ∈ □̃⁹` (the path through `y`). -/
lemma dist_single_le {ω : RWalk hD RW} {q : Cube S hM hR} (hω : ω.cubes = [(q, 0)])
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ enl q 9) (y' : Site (SequenceAverages.N0 S)) :
    ω.dist y y' ≤ S.dF y y' := by
  obtain ⟨cubes, hne, hmem, hchain⟩ := ω
  simp only at hω
  subst hω
  unfold RWalk.dist
  refine csInf_le ⟨0, fun d hd => ?_⟩ ⟨fun _ => y, fun l => ?_, Nat.one_pos, ?_⟩
  · obtain ⟨z, -, hl, rfl⟩ := hd
    refine add_nonneg (add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg
  · have hl : l = ⟨0, Nat.one_pos⟩ := Fin.ext (by
      have h : (l : ℕ) < 1 := l.isLt
      show (l : ℕ) = 0; omega)
    subst hl
    exact hy
  · simp [S.dF_self]

open Classical in
/-- **A family of walk terms with one cube, bounded at the point itself**: as `oneCube_family`, with
`[K_ιf]_y ≤ b a_y^p[f]_y` on `□̃⁴`; since `d_ω(y, y) = 0` the constants are `(b, p, δ)`, without the factor `e^{δD}`. -/
theorem oneCube_family_self {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (κ₁ : ObjKind (S := S) E₁) (κ₂ : ObjKind (S := S) E₂)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {I : Type*} (cube : I → Cube S hM hR)
    (hinj : Function.Injective cube) (ω : I → RWalk hD RW) (hω : ∀ ι, (ω ι).cubes = [(cube ι, 0)])
    (K : I → Quad S N → E₁ →L[ℂ] E₂) {b : ℝ} (hb : 0 ≤ b) (p : ℤ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hn : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (hreads : ∀ ι Φ, Admissible hD RW 𝔔 (enl (cube ι) 9) Φ → ∀ f, K ι Φ f = K ι Φ (κ₁.rest (enl (cube ι) 4) f))
    (hvan : ∀ ι Φ, Admissible hD RW 𝔔 (enl (cube ι) 9) Φ → ∀ f (y : WalkLocal.Bp S),
      y.1 ∉ enl (cube ι) 4 → κ₂.blk Φ.U (K ι Φ f) y = 0)
    (hbound : ∀ ι Φ, Admissible hD RW 𝔔 (enl (cube ι) 9) Φ → ∀ f (y : WalkLocal.Bp S), y.1 ∈ enl (cube ι) 4 →
      κ₂.blk Φ.U (K ι Φ f) y ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p * κ₁.blk Φ.U f y)
    (hloc : ∀ ι Φ Φ', Φ.EqOn Φ' (enl (cube ι) 9) → K ι Φ = K ι Φ')
    (hholo : ∀ ι (U : Config N (SequenceAverages.N0 S)) v, Admissible hD RW 𝔔 (enl (cube ι) 9) (Quad.move U v) →
      AnalyticAt ℂ (fun v' => K ι (Quad.move U v')) v)
    (hcov : ∀ ι Φ (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.complexified) →
      Admissible hD RW 𝔔 (enl (cube ι) 9) Φ →
      Admissible hD RW 𝔔 (enl (cube ι) 9) (Φ.gauge u) → ∀ f, K ι (Φ.gauge u) (κ₁.act u f) = κ₂.act u (K ι Φ f)) :
    IsWalkFamily G κ₁ κ₂ 𝔔 b p δ ω (fun _ => b) K := by
  have hfl := fun ι => first_last_single (hω ι)
  have hX := fun ι => X_single (hω ι)
  refine ⟨fun _ => hb, fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ hΦ f y hy => ?_, fun ι Φ Φ' h => hloc ι Φ Φ' (by rw [← hX ι]; exact h),
    fun ι U v _ _ _ φ _ hΦ => holo_of_analyticAt (hholo ι U v (by rw [← hX ι]; exact hΦ)) φ,
    fun ι Φ u hu hΦ hΦ' f => hcov ι Φ u hu (by rw [← hX ι]; exact hΦ) (by rw [← hX ι]; exact hΦ') f, ?_⟩
  · rw [(hfl ι).2]
    exact hreads ι Φ (by rw [← hX ι]; exact hΦ) f
  · rw [(hfl ι).1] at hy
    exact hvan ι Φ (by rw [← hX ι]; exact hΦ) f y hy
  · rw [(hfl ι).1] at hy
    rw [(hfl ι).2]
    have hc : 0 ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p :=
      mul_nonneg hb (zpow_pos (WalkLocal.vectorBlockSpacing_pos S y.1) p).le
    have hy9 : y.1 ∈ enl (cube ι) 9 := by
      have : y.1 ∈ enl (cube ι) 4 := hy
      unfold enl tcube at this ⊢
      have hs := sM_pos (S := S) (cube ι).1
      simp only [Set.mem_setOf_eq] at this ⊢
      push_cast at this ⊢
      linarith
    have hd0 := dist_single_self (hω ι) hy9
    have he1 : 1 ≤ Real.exp (-(δ * (ω ι).dist y.1 y.1)) :=
      Real.one_le_exp (by have := mul_nonpos_of_nonneg_of_nonpos hδ hd0; linarith)
    have hmem : y ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (cube ι, 0).1 ((cube ι, 0).2 + 4)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
    calc κ₂.blk Φ.U (K ι Φ f) y ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p * κ₁.blk Φ.U f y :=
          hbound ι Φ (by rw [← hX ι]; exact hΦ) f y hy
      _ ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p *
            (Real.exp (-(δ * (ω ι).dist y.1 y.1)) * κ₁.blk Φ.U f y) := by
          refine mul_le_mul_of_nonneg_left ?_ hc
          calc κ₁.blk Φ.U f y = 1 * κ₁.blk Φ.U f y := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right he1 (hn _ _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun y' : WalkLocal.Bp S => Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y')
          (fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _ _)) hmem) hc
  · intro q r s hs
    by_cases hne : s.Nonempty
    · obtain ⟨ι₀, hι₀⟩ := hne
      have hsub : s ⊆ {ι₀} := fun ι hι => by
        have h1 := hs ι hι
        have h2 := hs ι₀ hι₀
        rw [(hfl ι).1] at h1
        rw [(hfl ι₀).1] at h2
        exact Finset.mem_singleton.2 (hinj ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm))
      calc ∑ ι ∈ s, b ≤ ∑ ι ∈ ({ι₀} : Finset I), b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hb
        _ = b := Finset.sum_singleton _ _
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact hb

end WalkFamilies
end CoreLean

end
