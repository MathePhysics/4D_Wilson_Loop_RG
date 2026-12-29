module

public import CoreLean.WilsonLoop.Core.ComplexComparisonAction
public import CoreLean.WilsonLoop.Core.WilsonPartMoves
public import CoreLean.WilsonLoop.Core.WilsonPartReal
public import CoreLean.WilsonLoop.Core.WilsonTailBox

/-!
# The coupling term of the Wilson tail at a pair — `lem:wilson-tail-complex`

In `T(P) = 𝖶_X(P; f; 1) - W^loc_X(P; f)`, with the inner local part (`Label.localWilsonPartInner`),
the change of the coupling `e = g''(·)⁻² - g_n⁻²` remains in the term `A(eχ_out, c₁)` only
(`Label.AreSmallOld.wilsonPart_sub_localInner_eq`).  Its weight has
no factor `g_n⁻²`, and it has no decay: it is at most `(N+1)β_max` on the plaquettes based in `X^∼`
outside `W_h`.  So the Core bounds its change from one pair to another directly, by
`lem:wilson-configurations` and `lem:weighted-action`:

`|A(eχ_out, c₁[P]) - A(eχ_out, c₁[P₀])| ≤ C(N+1)β_max 𝒩_𝖻 (t_X + b₀)b₀`,

`t_X` the bound of the plaquettes of the configuration at the base.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.norm_wilsonOuterCoupling_sub_le`: the bound for a smooth
  move of a gauge field.
* `CoreLean.WilsonLoop.Label.AreSmallOld.HasWilsonPartMoves.norm_wilsonOuterCoupling_sub_le`: the
  bound at a pair, against the centre of `c₁`.

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-tail`, `lem:wilson-configurations`,
  `lem:weighted-action`, `lem:treated-coupling`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The body of a component off the old region lies in `Ω₁`**: in `X` the complement of `Ω₁`
lies in `W_h`, and off `X` the body lies in `Ω_n`. -/
theorem IsSmallOld.mem_Ω_one_of_mem_bodyDomain_of_notMem_oldNbhd {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {x : Site C.size}
    (hx : x ∈ ℓ.bodyDomain X 0) (ho : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0) : x ∈ ℓ.Ω 1 := by
  by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
  · by_contra h
    exact ho (hX.sdiff_Ω_one_subset_oldNbhd 0 (mem_sdiff.2 ⟨hxX, h⟩))
  · exact ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hX.oldOrder_lt)
      (hX.mem_Ω_of_mem_bodyDomain_of_notMem (Nat.zero_le 3) hx hxX)

/-- **A plaquette of the body based off the old region lies in `W⁺`**: its base point lies in
`Ω₁`, and `W⁺` contains the sites within `2L` of `Ω₁`. -/
theorem IsSmallOld.plaqCorners_subset_supportPlus {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {p : Site C.size × Fin 4 × Fin 4}
    (hp : p.2.1 ≠ p.2.2) (hx : p.1 ∈ ℓ.bodyDomain X 0) (ho : p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0) :
    plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus := fun _ hz ↦
  ℓ.hasCollar_supportPlus _ _ (hX.mem_Ω_one_of_mem_bodyDomain_of_notMem_oldNbhd hx ho)
    ((dinf_le_one_of_mem_plaqCorners hp hz (mem_plaqCorners_self _ _ _)).trans
      (Nat.mul_pos two_pos C.L_pos))

/-- **The change of the coupling term of the outer plaquettes along a move** (Core,
`lem:wilson-tail-complex`): let `c'` be a smooth move of the gauge field `c` on the part
`𝖻_X ∩ W⁺` of the body of `X`, in
the units of the layers of a sequence of the size `s < 1/8192` at the sites of `X^∼`, and let the
plaquettes `p` of `c` with `χ_out(p) ≠ 0` based outside `W_h` be at most `α (a₀/a_i)²`, `i` the
layer of the base point.  Then

`|A(eχ_out, c') - A(eχ_out, c)| ≤ 504 (N+1)β_max 𝒩_𝖻 s (√𝗇 α + 160 s)`. -/
theorem IsSmallOld.norm_wilsonOuterCoupling_sub_le {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (h : ℓ.Separated)
    {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ) {g : ℕ → ℝ} {β : ℝ}
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β)
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} {D : DomainSeq C.toScales e he R} {W : Finset (Site C.size)}
    (hW : ℓ.bodyDomain X 0 ∩ ℓ.supportPlus ⊆ W) {c : GField G C.size} {t : Site C.size → ℝ} {H : Form1 N C.size}
    {w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {c' : Config N C.size}
    (hc : D.IsSmoothLayerMove G W c.toConfig t H w c') {s α : ℝ} (hs₀ : 0 ≤ s) (hs : s < 1 / 8192)
    (ht : ∀ x ∈ ℓ.componentNbhd X 1, t x ≤ s) (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512)
    (hplaq : ∀ p ∈ plaquettesIn (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus),
      p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → ℓ.wilsonOuterWeight X p ≠ 0 →
      (plaqDev c p : ℝ) ≤ α * (C.spacing 0 / C.spacing (D.toDomSeq.sc p.1)) ^ 2) :
    ‖ℓ.wilsonOuterCoupling X g φ c' - ℓ.wilsonOuterCoupling X g φ c.toConfig‖ ≤
      504 * ((P.depth + 1) * β) * ℓ.wilsonCount P X D.toDomSeq.sc *
        (s * (Real.sqrt N * α + 160 * s)) := by
  have hβ₀ := (abs_nonneg _).trans (hβ n hX.oldOrder_lt.le le_rfl)
  have hNβ : 0 ≤ (P.depth + 1) * β := by positivity
  -- the plaquettes of the weight are based in `X^∼` outside `W_h`, and `χ_out = 1` there
  have key (p : Site C.size × Fin 4 × Fin 4) (hp : p.2.1 < p.2.2)
      (hn : ℓ.wilsonOuterWeight X p ≠ 0) :
      p.1 ∈ ℓ.componentNbhd X 1 ∧ p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧
        ℓ.wilsonOuterWeight X p = 1 := by
    obtain ⟨hx, hw, hi⟩ := hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero (p := p)
      (A := p.1 ∈ ℓ.componentNbhd X 1)
      (fun h ↦ ℓ.unionSites_subset_componentNbhd X (h (mem_plaqCorners_self _ _ _))) hp
      (by simpa [wilsonOuterWeight, Set.indicator] using hn)
    exact ⟨hx, hw, by simp [wilsonOuterWeight, hx, hi]⟩
  set ζ := (fun p : Site C.size × Fin 4 × Fin 4 ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) *
    ℓ.wilsonOuterWeight X with hζ
  have hB {x : Site C.size} (hx : x ∈ ℓ.componentNbhd X 1) : x ∈ ℓ.bodyDomain X 0 :=
    (hX.componentNbhd_one_subset_nearComponent.trans nearComponent_subset_bodyDomain) hx
  have hon (U : Config N C.size) : ℓ.wilsonOuterCoupling X g φ U =
      plaquetteActionOn (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) ζ U := by
    rw [wilsonOuterCoupling, ← hζ, plaquetteActionOn_eq_plaquetteAction_ite,
      ← plaquetteAction_ite_of_mem (w := ζ) (Pl := {p | plaqCorners p.1 p.2.1 p.2.2 ⊆
        ℓ.bodyDomain X 0 ∩ ℓ.supportPlus}) fun p hp h0 ↦ by
          obtain ⟨hx, hw, -⟩ := key p hp (right_ne_zero_of_mul h0)
          exact mem_filter.2 ⟨mem_univ _, subset_inter (plaqCorners_subset_bodyDomain hx hp.ne)
            (hX.plaqCorners_subset_supportPlus hp.ne (hB hx) hw)⟩]
    simp only [mem_filter, mem_univ, true_and]
  rw [hon, hon]
  have ht₀ {x : Site C.size} (hx : x ∈ ℓ.componentNbhd X 1)
      (ho : x ∉ ℓ.oldNbhd X (P.oldOrder n) 0) : 0 ≤ t x :=
    hc.bound_nonneg (hW (mem_inter.2 ⟨hB hx, ℓ.hasCollar_supportPlus.Ω_one_subset
      (hX.mem_Ω_one_of_mem_bodyDomain_of_notMem_oldNbhd (hB hx) ho)⟩))
  refine (hc.norm_plaquetteActionOn_sub_le hW (w₀ := fun _ ↦ (P.depth + 1) * β) (fun _ ↦ hNβ)
    (fun p hp ↦ ?_) (Q := ℓ.componentNbhd X 1 \ ℓ.oldNbhd X (P.oldOrder n) 0) (fun p hp h0 ↦ ?_)
    (α := fun _ ↦ α) (fun _ _ ↦ hα) (fun _ _ ↦ hαs) (fun p hp h0 ↦ ?_)
    (fun x hx ↦ ht₀ (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2)
    fun x hx ↦ (ht x (mem_sdiff.1 hx).1).trans_lt hs).trans ?_
  · obtain ⟨hlt, -⟩ := mem_plaquettesIn.1 hp
    rw [hζ, Pi.mul_apply, abs_mul]
    by_cases h0 : ℓ.wilsonOuterWeight X p = 0
    · rw [h0, abs_zero, mul_zero]
      positivity
    obtain ⟨hx, hw, h1⟩ := key p hlt h0
    rw [h1, abs_one, mul_one]
    exact hX.abs_invCouplingSq_sub_le_of_mem_componentNbhd h hφ hβ hx hw
  · obtain ⟨hx, hw, -⟩ := key p (mem_plaquettesIn.1 hp).1 (right_ne_zero_of_mul h0)
    exact mem_sdiff.2 ⟨hx, hw⟩
  · have h0 := right_ne_zero_of_mul h0
    exact hplaq p hp (key p (mem_plaquettesIn.1 hp).1 h0).2.1 h0
  · rw [wilsonCount, mul_assoc 504, mul_assoc 504, mul_assoc ((P.depth + 1) * β), sum_mul,
      mul_sum _ _ ((P.depth + 1) * β)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx ↦ ?_) (by norm_num)
    obtain ⟨hx, ho⟩ := mem_sdiff.1 hx
    have := ht₀ hx ho
    have := ht x hx
    rw [mul_comm ((_ : ℝ) ^ 4)]
    gcongr

/-- **The coupling term of the outer plaquettes at a pair, against the centre of `c₁`** (Core,
`lem:wilson-tail-complex`): let the configurations of the Wilson part at `𝐔` be moves of their
centres of the size `t < 1/8192` (`lem:wilson-configurations`, `t = C_m b₀`), and let the plaquettes
of the centre `c` of `c₁` have the bound `α` where `lem:wilson-tail` asks it
(`Label.AreSmallOld.IsWilsonTailAt.body_plaq`).  Then

`|A(eχ_out, c₁[𝐔]) - A(eχ_out, c)| ≤ 504 (N+1)β_max 𝒩_𝖻 t (√𝗇 α + 160 t)`.

At two pairs over one gauge field the bound holds twice, with the same centre. -/
theorem AreSmallOld.HasWilsonPartMoves.norm_wilsonOuterCoupling_sub_le [CompactSpace G.carrier]
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G} {t : ℝ}
    {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}
    (hm : h𝒳.HasWilsonPartMoves hL 𝔫 R s hX 𝒵 f t U H₁ H₂ H₃) (h : ℓ.Separated)
    {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ) {g : ℕ → ℝ} {β : ℝ}
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β) (ht₀ : 0 ≤ t)
    (ht : t < 1 / 8192) {α : ℝ} (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512)
    (hplaq : ∀ p ∈ plaquettesIn (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus),
      p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 →
      ℓ.wilsonOuterWeight X p ≠ 0 → (plaqDev 𝒵.chain.field₁ p : ℝ) ≤ α * (C.spacing 0 /
        C.spacing ((ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc p.1)) ^ 2) :
    ‖ℓ.wilsonOuterCoupling X g φ (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃) -
        ℓ.wilsonOuterCoupling X g φ 𝒵.chain.field₁.toConfig‖ ≤
      504 * ((P.depth + 1) * β) *
        ℓ.wilsonCount P.toOperationParams X
          (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc *
        (t * (Real.sqrt N * α + 160 * t)) := by
  obtain ⟨H, w, hbody⟩ := hm.body
  exact (h𝒳 X hX).norm_wilsonOuterCoupling_sub_le h hφ hβ subset_rfl hbody ht₀ ht
    (fun x hx ↦ (ite_eq_left ((h𝒳 X hX).componentNbhd_one_subset_nearComponent hx)).le) hα hαs hplaq

end CoreLean.WilsonLoop.Label
