module

public import CoreLean.WilsonLoop.Core.ComponentRotationNumbers
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.BoundaryMove
public import CoreLean.WilsonLoop.Core.ReadBoundary
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units

/-!
# The rotation in a treated component

Core, `lem:component-rotation`, `eq:third-pair`, and the remark on anchors.
The factors at a site are taken in the order of the third link. In the inner
region only the first comparison contributes to the adjoint bound.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.ComponentRotation

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The two formulae of `eq:third-pair` give the same product form.
In the inner region take `e = w'`, `h = w'' w̃` and the other factors
trivial. Where the cut-off is one take `e = κ₁` alone. -/
def rotation_product (z v e h υ θ u : (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
  z * v * (e * h * υ * θ⁻¹ * u)⁻¹

/-- Products and inverses preserve holomorphy in `eq:third-pair`. -/
theorem analyticAt_rotation_product {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {z v e h υ θ u : F → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : F}
    (ha : ∀ f ∈ [z,v,e,h,υ,θ,u], AnalyticAt ℂ (fun y ↦ (f y : Matrix (Fin N) (Fin N) ℂ)) x) :
    AnalyticAt ℂ (fun y ↦ (rotation_product (z y) (v y) (e y) (h y) (υ y) (θ y) (u y) :
      Matrix (Fin N) (Fin N) ℂ)) x := by
  have hk : AnalyticAt ℂ (fun y ↦ (↑(e y * h y * υ y * (θ y)⁻¹ * u y) : Mat)) x :=
    ((((ha e (by simp)).fun_mul (ha h (by simp))).fun_mul (ha υ (by simp))).fun_mul
      (ha θ (by simp)).val_units_inv).fun_mul (ha u (by simp))
  exact ((ha z (by simp)).fun_mul (ha v (by simp))).fun_mul hk.val_units_inv

/-- Membership in the gauge group at real arguments, and in its
complexification at complex arguments. -/
theorem rotation_product_mem {H : Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {z v e h υ θ u : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hm : ∀ f ∈ [z,v,e,h,υ,θ,u], f ∈ H) :
    rotation_product z v e h υ θ u ∈ H :=
  H.mul_mem (H.mul_mem (hm z (by simp)) (hm v (by simp)))
    (H.inv_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (hm e (by simp))
      (hm h (by simp))) (hm υ (by simp))) (H.inv_mem (hm θ (by simp)))) (hm u (by simp))))

/-- The exponential in the transition part of `eq:third-pair` costs at
most four times the deviation of `ϖ`. -/
theorem norm_rotation_cutoff {w : (Matrix (Fin N) (Fin N) ℂ)ˣ} {δ χ : ℝ}
    (hχ : χ ∈ Set.Icc (0 : ℝ) 1) (hw : ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ)
    (hs : δ ≤ 1 / 2) :
    ‖(expU (Complex.I • ((-(χ : ℂ)) • ((1 / Complex.I) •
      LogM (w : Matrix (Fin N) (Fin N) ℂ)))) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 4 * δ := by
  have hδ := (norm_nonneg _).trans hw
  have ht : ‖(-(χ : ℂ)) • ((1 / Complex.I) • LogM (w : Mat))‖ ≤ 2 * δ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ.1,
      norm_smul_logM]
    refine (mul_le_of_le_one_left (norm_nonneg _) hχ.2).trans
      ((norm_logM_le_div (hw.trans_lt (by linarith))).trans ?_)
    rw [div_le_iff₀ (by linarith)]
    linarith only [hw, mul_le_mul_of_nonneg_left (hw.trans hs) hδ]
  exact (norm_expU_I_smul_sub_one_le_two_mul (ht.trans (by linarith))).trans (by linarith)

private theorem adBound_reverse {v : (Matrix (Fin N) (Fin N) ℂ)ˣ} {a : ℝ}
    (hv : AdBound v a) : AdBound v⁻¹ a := fun Z ↦ ⟨(hv Z).2, by rw [inv_inv]; exact (hv Z).1⟩

private theorem adBound_near_one [NeZero N] {v : (Matrix (Fin N) (Fin N) ℂ)ˣ} {δ : ℝ}
    (hs : δ ≤ 1 / 16) (hv : ‖(v : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ) :
    AdBound v (1 + 5 * δ) := by
  have hδ := (norm_nonneg _).trans hv
  have h : AnchorBound v (2 * δ) := ⟨by linarith, v.norm_inv_sub_one_le_two_mul hv (by linarith)⟩
  exact h.adBound (by linarith only [mul_le_mul_of_nonneg_left hs hδ, hδ])

private theorem adBound_extend {v w : (Matrix (Fin N) (Fin N) ℂ)ˣ} {δ a b : ℝ}
    (hδ : 0 ≤ δ) (hs : δ ≤ 1 / 16) (ha : 0 ≤ a) (hb : a + 5 + a * 5 / 16 ≤ b)
    (hv : AdBound v (1 + a * δ)) (hw : AdBound w (1 + 5 * δ)) :
    AdBound (v * w) (1 + b * δ) := by
  refine (hv.mul (by positivity) (by positivity) hw).mono ?_
  linarith only [mul_le_mul_of_nonneg_right hb hδ, mul_le_mul_of_nonneg_left hs
    (mul_nonneg ha hδ)]

/-- `eq:component-rotation` from the bounds of the five complex factors
of the third link and the cut-off. The common bound is `C λ(x) E`. -/
theorem component_rotation [NeZero N] {z v e h υ θ u : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {C l E : ℝ} (hs : C * l * E ≤ 1 / 16) (hv : v ∈ G.carrier) (hh : h ∈ G.carrier)
    (hz : ‖(z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * l * E)
    (he : ‖(e : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * l * E)
    (hυ : ‖(υ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * l * E)
    (hθ : ‖(θ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * l * E)
    (hu : ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * l * E) :
    AdBound (rotation_product z v e h υ θ u) (1 + 50 * C * l * E) := by
  have hδ := (norm_nonneg _).trans hz
  have h₁ : AdBound (e * h) (1 + 5 * (C * l * E)) := by
    have ht := adBound_reverse ((adBound_reverse (adBound_near_one hs he)).mul_left
      (G.carrier.inv_mem hh))
    simpa only [mul_inv_rev,inv_inv] using ht
  have h₂ := adBound_extend (b := 12) hδ hs (by norm_num) (by norm_num) h₁ (adBound_near_one hs hυ)
  have h₃ := adBound_extend (b := 21) hδ hs (by norm_num) (by norm_num) h₂
    (adBound_reverse (adBound_near_one hs hθ))
  have h₄ := adBound_extend (b := 33) hδ hs (by norm_num) (by norm_num) h₃ (adBound_near_one hs hu)
  have h₅ := adBound_extend (b := 50) hδ hs (by norm_num) (by norm_num)
    (adBound_reverse ((adBound_reverse h₄).mul_left hv)) (adBound_reverse (adBound_near_one hs hz))
  rw [show 50 * C * l * E = 50 * (C * l * E) by ring, rotation_product, mul_assoc]
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using adBound_reverse h₅

/-- Outside the inner region, `eq:third-pair` and `eq:link` give the
following estimate. The letter `D` bounds the scalar quantities in the
paragraph on the numbers of the chain in `lem:component-rotation`, in
units of `E`. Here `s` bounds the sources of the flow on the refined
block, and `Cu` includes the product estimate in `eq:argument-lipschitz`. -/
theorem component_rotation_outer [NeZero N]
    {z v e h υ θ u : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {C₃₁ C₃₂ Cl cg Cu Cfl D E σ m₂ r' q ρ τ s ε : ℝ}
    (h₃₁ : 0 ≤ C₃₁) (h₃₂ : 0 ≤ C₃₂) (hl : 0 ≤ Cl) (hg : 0 ≤ cg)
    (hU : 0 ≤ Cu) (hf : 0 ≤ Cfl) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hn : ∀ a ∈ [σ,m₂,r',ρ,τ,s,ε], a ≤ D * E) (hq : q ≤ E)
    (hv : v ∈ G.carrier) (hh : h ∈ G.carrier)
    (he : ‖(e : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C₃₁ * (σ + m₂ + r') + q)
    (hυ : ‖(υ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ Cl * (ρ + m₂ + τ))
    (hθ : ‖(θ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ cg * s)
    (hu : ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ Cu * (Cfl * s + τ))
    (hz : z = 1 ∨ ∃ (χ : ℝ) (w : (Matrix (Fin N) (Fin N) ℂ)ˣ), χ ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C₃₂ * ε ∧
      z = expU (Complex.I • ((-(χ : ℂ)) • ((1 / Complex.I) •
        LogM (w : Matrix (Fin N) (Fin N) ℂ))))) :
    let K := 1 + (4 * C₃₂ + 3 * C₃₁ + 3 * Cl + cg + Cu * (Cfl + 1)) * D
    E ≤ 1 / (16 * K) →
    AdBound (rotation_product z v e h υ θ u) (1 + 50 * K * E) := by
  intro K hsmall
  have hK : 0 < K := by unfold K; positivity
  have hsm : K * E ≤ 1 / 16 := by
    have h := (le_div_iff₀ (by positivity)).1 hsmall
    linarith only [h]
  have h₁ : 0 ≤ C₃₁ * (D * E) := by positivity
  have h₂ : 0 ≤ C₃₂ * (D * E) := by positivity
  have h₃ : 0 ≤ Cl * (D * E) := by positivity
  have h₄ : 0 ≤ cg * (D * E) := by positivity
  have h₅ : 0 ≤ Cu * (Cfl * (D * E) + D * E) := by positivity
  have hcut : ‖(z : Mat) - 1‖ ≤ K * E := by
    rcases hz with rfl|⟨χ,w,hχ,hw,rfl⟩
    · simpa using mul_nonneg hK.le hE
    have hzK : 4 * (C₃₂ * (D * E)) ≤ K * E := by
      unfold K
      linarith only [h₁,h₃,h₄,h₅,hE]
    exact (norm_rotation_cutoff hχ (hw.trans (mul_le_mul_of_nonneg_left (hn ε (by simp)) h₃₂))
      (by linarith only [hzK,hsm])).trans hzK
  rw [show 50 * K * E = 50 * K * 1 * E by ring]
  apply component_rotation (G := G) (by simpa using hsm) hv hh
  · simpa using hcut
  · rw [mul_one]
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hn σ (by simp)) (hn m₂ (by simp))) (hn r' (by simp))) h₃₁
    unfold K
    linarith only [he,h,hq,h₂,h₃,h₄,h₅]
  · rw [mul_one]
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hn ρ (by simp)) (hn m₂ (by simp))) (hn τ (by simp))) hl
    unfold K
    linarith only [hυ,h,h₁,h₂,h₄,h₅,hE]
  · rw [mul_one]
    unfold K
    linarith only [hθ,mul_le_mul_of_nonneg_left (hn s (by simp)) hg,h₁,h₂,h₃,h₅,hE]
  · rw [mul_one]
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hn s (by simp)) hf) (hn τ (by simp))) hU
    unfold K
    linarith only [hu,h,h₁,h₂,h₃,h₄,hE]

/-- The inner formula `t = (w' w'' w̃)⁻¹` of `eq:third-pair` with
the first bound of `eq:third-inside-bounds` in its layer. -/
theorem component_rotation_inner [NeZero N] {w v v' : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {L h i : ℕ} {C₃₀ D E b ω σ : ℝ}
    (hC : 0 ≤ C₃₀) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : b ≤ 6 * σ) (hσ : σ ≤ D * E) (hω : ω ≤ E)
    (hv : v ∈ G.carrier) (hv' : v' ∈ G.carrier)
    (hw : ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      C₃₀ * ((b + ω) * oldLayerDecay L h i)) :
    let K := C₃₀ * (6 * D + 1)
    K * E ≤ 1 / 16 →
    AdBound (w * v * v')⁻¹ (1 + 5 * K * oldLayerDecay L h i * E) := by
  intro K hs
  have hd := oldLayerDecay_nonneg L h i
  have hd₁ : oldLayerDecay L h i ≤ 1 := by
    simpa [oldLayerDecay] using oldLayerDecay_anti L i (Nat.zero_le h)
  have hK : 0 ≤ K := by unfold K; positivity
  have h₁ : K * oldLayerDecay L h i * E ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hd₁) hE).trans hs
  have h₂ : ‖(w : Mat) - 1‖ ≤ K * oldLayerDecay L h i * E := by
    refine hw.trans ?_
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show b + ω ≤ (6 * D + 1) * E by linarith only [hb,hσ,hω]) hd) hC
    exact h.trans_eq (by unfold K; ring)
  rw [mul_assoc w,mul_inv_rev,show 5 * K * oldLayerDecay L h i * E =
    5 * (K * oldLayerDecay L h i * E) by ring]
  exact (adBound_reverse (adBound_near_one h₁ h₂)).mul_left
    (G.carrier.inv_mem (G.carrier.mul_mem hv hv'))

/-- The two-sided estimate at a relic anchor in `lem:component-rotation`.
Each factor may also enter inverted, as in the change of gauge of a lower chain. -/
theorem anchorBound_product {a b c : (Matrix (Fin N) (Fin N) ℂ)ˣ} {ν : ℝ}
    (hν : ν ≤ 1 / 16)
    (h : ∀ w ∈ [a,b,c], ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ν ∨
      ‖(↑w⁻¹ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ν) :
    AnchorBound (a * b * c) (8 * ν) := by
  have h₀ : 0 ≤ ν := (h a (by simp)).elim ((norm_nonneg _).trans ·) ((norm_nonneg _).trans ·)
  have hn {w : (Mat)ˣ} (hw : ‖(w : Mat) - 1‖ ≤ ν) : AnchorBound w (2 * ν) :=
    ⟨by linarith, w.norm_inv_sub_one_le_two_mul hw (by linarith)⟩
  have hd (w) (hw : w ∈ [a,b,c]) : AnchorBound w (2 * ν) := by
    rcases h w hw with hw | hw
    · exact hn hw
    · simpa only [inv_inv] using (hn hw).inv
  have ha := hd a (by simp)
  have hb := hd b (by simp)
  have hc := hd c (by simp)
  have h₂ := mul_le_mul_of_nonneg_left hν h₀
  have h₃ := mul_le_mul_of_nonneg_left h₂ h₀
  have hp : (1 + 2 * ν) * (1 + 2 * ν) * (1 + 2 * ν) - 1 ≤ 8 * ν := by
    linarith only [h₀,h₂,h₃]
  refine ⟨(norm_mul_mul_sub_one_le ha.1 hb.1 hc.1).trans hp, ?_⟩
  rw [mul_inv_rev, mul_inv_rev, ← mul_assoc]
  exact (norm_mul_mul_sub_one_le hc.2 hb.2 ha.2).trans hp

/-- The rotation clause of `def:other-terms` on the part of a support
in a treated component. The layer at a site outside the old region can
be taken to be `i` since then `h ≤ i`. -/
theorem isRotation_component {C : CubeSystem} {S : Finset (Site C.size)}
    {Ω : ℕ → Finset (Site C.size)} {ρ : BoundaryRadii} {j n h : ℕ}
    {t : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {K E : ℝ}
    (hj : j ≤ n) (hρ : ρ.IsValid j) (ht : ∀ x ∈ S, t x ∈ G.complexified)
    (hb : ∀ x ∈ S, ∀ i, 1 ≤ i → i ≤ j → (x ∈ Ω i ∨ i = 1) → x ∉ Ω (i + 1) →
      ∃ l ≤ i, AdBound (t x) (1 + K * oldLayerDecay C.L h l * E))
    (hr : ∀ i l : ℕ, 1 ≤ i → i ≤ j → j ≤ n → l ≤ i →
      K * oldLayerDecay C.L h l * E ≤ 7 / 8 * ρ.rotation i * 2⁻¹ ^ (j - i)) :
    IsRotation G Ω ρ j S t := by
  intro x hx
  refine ⟨ht x hx, fun i hi hij hx₁ hx₂ ↦ ?_⟩
  obtain ⟨l,hl,had⟩ := hb x hx i hi hij hx₁ hx₂
  have hmargin : 7 / 8 ≤ ρ.margin := by
    rcases hρ.margin_eq with e|e
    · exact e.ge
    · rw [e]; norm_num
  refine had.mono (add_le_add_right ((hr i l hi hij hj hl).trans ?_) _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmargin
    (hρ.rotation_mem i hi hij).1.le) (by positivity)

/-- The rotation of a term from the three cases of `eq:third-pair`.
In the outer case the five bounds are those of the transition,
`prop:third-configuration`(iii), `eq:link-bounds`, `eq:flow`, and
`eq:argument-lipschitz`, with a common constant. Inside, the site may
be in layer zero. -/
theorem forSmall_component_factors [NeZero N] (G : GaugeGroup N)
    (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    (hp : 0 < D.p₀) (hq : 0 ≤ D.q₀) (hq' : D.q₁ = D.q₀)
    {cθ K B : ℝ} (hc : 0 < cθ) (hK : 0 ≤ K) (hB : 0 ≤ B) (p : ℝ) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      ∀ E : ℝ, E ≤ B * s.ĝ n * logInv (s.ĝ n) ^ p →
      ∀ (j : ℕ) (ρ : BoundaryRadii), j ≤ n → ρ.IsValid j →
      (∀ i, 1 ≤ i → i ≤ j → ρ.rotation i = s.turnRadius C.k cθ i) →
      ∀ (Ω : ℕ → Finset (Site C.size)) (S : Finset (Site C.size))
        (t : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x ∈ S, t x ∈ G.complexified) →
      (∀ x ∈ S, ∀ i, 1 ≤ i → i ≤ j → (x ∈ Ω i ∨ i = 1) → x ∉ Ω (i + 1) →
        (∃ (l : ℕ) (w v : (Matrix (Fin N) (Fin N) ℂ)ˣ), l ≤ i ∧ v ∈ G.carrier ∧
          t x = (w * v)⁻¹ ∧ ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            K * oldLayerDecay L (n - d) l * E) ∨
        (n - d ≤ i ∧ ∃ z v e h υ θ u : (Matrix (Fin N) (Fin N) ℂ)ˣ,
          v ∈ G.carrier ∧ h ∈ G.carrier ∧ t x = rotation_product z v e h υ θ u ∧
          ∀ a ∈ [z,e,υ,θ,u], ‖(a : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * E)) →
      IsRotation G Ω ρ j S t := by
  refine (forSmall_component_rotation D hL hp hq hq' hc
    (show 0 ≤ 50 * K by positivity) hB p).mono ?_
  intro s C hnum hCL n hn N₀ d hd E hE j ρ hj hρ hrad Ω S t ht hfac
  have hr (i l : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hl : l ≤ i) :
      50 * K * oldLayerDecay L (n - d) l * E ≤
        7 / 8 * ρ.rotation i * 2⁻¹ ^ (j - i) := by
    rw [hrad i hi hij]
    exact hnum hCL n hn N₀ d hd E hE i j l hi hij hj hl
  refine isRotation_component (K := 50 * K) (E := E) (h := n - d) hj hρ ht ?_
    (fun i l hi hij _ hl ↦ by rw [hCL]; exact hr i l hi hij hl)
  intro x hx i hi hij hx₁ hx₂
  have hs (l) (hl : l ≤ i) : K * oldLayerDecay L (n - d) l * E ≤ 1 / 16 := by
    have ht := hρ.rotation_mem i hi hij
    have hu := (hr i l hi hij hl).trans (mul_le_of_le_one_right
      (mul_nonneg (by norm_num) ht.1.le) (pow_le_one₀ (by norm_num) (by norm_num)))
    linarith only [hu,ht.2]
  rw [hCL]
  rcases hfac x hx i hi hij hx₁ hx₂ with ⟨l,w,v,hl,hv,he,hw⟩ |
    ⟨hle,z,v,e,h,υ,θ,u,hv,hh,he,ha⟩
  · refine ⟨l,hl,?_⟩
    rw [he, mul_inv_rev]
    have hpos := (norm_nonneg _).trans hw
    exact ((adBound_reverse (adBound_near_one (hs l hl) hw)).mul_left
      (G.carrier.inv_mem hv)).mono (by linarith only [hpos])
  · refine ⟨i,le_rfl,?_⟩
    have heq : oldLayerDecay L (n - d) i = 1 := by
      simp [oldLayerDecay,Nat.sub_eq_zero_of_le hle]
    have hs' := hs i le_rfl
    rw [heq,mul_one] at hs' ⊢
    rw [he]
    simpa only [mul_one] using component_rotation (l := 1) (E := E) (C := K)
      (by simpa using hs') hv hh (z := z) (e := e) (υ := υ) (θ := θ) (u := u)
      (by simpa using ha z (by simp)) (by simpa using ha e (by simp))
      (by simpa using ha υ (by simp)) (by simpa using ha θ (by simp))
      (by simpa using ha u (by simp))

/-- The small rotation and the room at a relic anchor, simultaneously
for every term order up to `n`. The number `ν` is the common bound of
the three factors, as in the remark after `lem:component-rotation`. -/
theorem forSmall_component_anchors (N : ℕ) (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    (hp : 0 < D.p₀) (hq : 0 ≤ D.q₀) (hq' : D.q₁ = D.q₀) {f c B δ : ℝ}
    (hf : 0 < f) (hc : 0 < c) (hB : 0 ≤ B) (hδ : 0 < δ) (p : ℕ) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      ∀ m j : ℕ, m ≤ j → j ≤ n → ∀ R : EvaluationRadii,
      R.ρ₀ m = s.α₀ m / f → R.ρ₁ m = s.α₁ m / f → R.ρ₂ m = c * R.ρ₀ m →
      ∀ ν : ℝ, ν ≤ B * Real.exp (-(δ * C.R (n - d + 1))) * oldLayerDecay L (n - d) m →
      ∀ (a b w : (Matrix (Fin N) (Fin N) ℂ)ˣ) (lam : ℝ), 7 / 8 ≤ lam →
      (∀ v ∈ [a,b,w], ‖(v : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ν ∨
        ‖(↑v⁻¹ : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ν) →
      AnchorBound (a * b * w) (lam * (C.anchorConst * R.ρ₂ m) * 2⁻¹ ^ (j - m)) ∧
        R.rotationMargin m (8 * ν) ≤ s.ĝ n ^ p := by
  refine ((forSmall_anchor_rotation D hL hq hq' hf hc hB hδ p).and
    (forSmall_basic D hp hq hq' (show 0 < min 1 (f / 2) by positivity) 0)).mono ?_
  intro s C h hCL n hn N₀ d hd m j hm hj R hr₀ hr₁ hr₂ ν hν a b w lam hlam hfac
  obtain ⟨hu, hroom⟩ := h.1 hCL n hn N₀ d hd m j hm hj R hr₀ hr₁ hr₂ ν hν
  have hρ : R.ρ₁ m ≤ 1 / 2 := by
    rw [hr₁,div_le_iff₀ hf]
    exact ((h.2.2.1 m (by omega)).2.2.2.2.trans (min_le_right _ _)).trans_eq (by ring)
  have hg : s.ĝ n ≤ 1 := (h.2.2.1 n hn).1.trans (min_le_left _ _)
  have hsmall : ν ≤ 1 / 16 := by
    have ht := hroom.trans (pow_le_one₀ (h.2.1 n hn).1.le hg)
    rw [EvaluationRadii.rotationMargin, div_le_iff₀ (R.ρ₁_pos m)] at ht
    linarith only [ht,hρ]
  exact ⟨(anchorBound_product hsmall hfac).mono (hu.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam
      (mul_pos C.anchorConst_pos (R.ρ₂_pos m)).le) (by positivity))), hroom⟩

private theorem forSmall_depth_and_tail (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    {δ : ℝ} (hδ : 0 < δ) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      1 ≤ logInv (s.ĝ n) ∧ (d : ℝ) ≤ logInv (s.ĝ n) ∧
        Real.exp (-(δ * C.R n)) ≤ s.ĝ n := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  refine forSmall_of_eventually D ?_
  filter_upwards [a.eventually_mul_depth_le_rpow hL 1 one_pos,
    a.eventually_forall_log_ref (Filter.eventually_ge_atTop 1),
    a.eventually_forall_ref (eventually_mul_exp_le_couplingThreshold 1 0 one_pos hδ
      (one_lt_two.trans_le a.two_le_r))] with γ hdep hall htail S ĝ hs hg hSL n hn N₀ d hd
  have hx := hall hs hg n hn
  have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth a ĝ n) :=
    ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 (one_pos.trans_le hx)
  obtain ⟨h₀,j,hj,he⟩ := hd
  obtain ⟨h₁,k,hk,heq⟩ := h'
  have hd : d = S.depth a ĝ n := by rw [he, heq, h₀.unique h₁, hj.unique hk]
  rw [ParameterSystem.stepNumbers_ĝ, logInv_eq_log_zpow, hd]
  exact ⟨hx, by simpa using hdep hs hg hSL n hn, by
    simpa [couplingThreshold] using htail hs hg n hn _ (hs.log_rpow_le_R hn)⟩

/-- The size on the left of `eq:move-smallness`. The two source terms
are bounded as in `eq:chain-conditions-sources`, taking a common rate
and using `R_n ≤ R_{h+1}`. The block size is fixed. -/
theorem forSmall_component_energy (D : ThresholdData) {L M : ℕ} (hL : 1 < L)
    (hp : 0 < D.p₀) (hq : 0 ≤ D.q₀) (hq' : D.q₁ = D.q₀)
    {B K δ f : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hδ : 0 < δ) (hf : 0 < f) (p : ℝ) :
    ∃ A ≥ (0 : ℝ), ∃ q : ℝ, ForSmall D fun s C => C.L = L → C.M = M →
      ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      ∀ (R : EvaluationRadii), R.ρ₀ n = s.α₀ n / f → R.ρ₁ n = s.α₁ n / f →
      ∀ t τ ω qE : ℝ,
        t + τ ≤ B * s.ĝ n * logInv (s.ĝ n) ^ p →
        ω ≤ B * Real.exp (-(δ * C.R n)) →
        (∃ j ≤ n, qE ≤ K * ((d : ℝ) + 1) * (s.δ' D j + Real.exp (-(δ * C.R n)))) →
        (C.M : ℝ) ^ 2 * (t + τ) + (C.M : ℝ) ^ 8 * (R.ρ₀ n + R.ρ₁ n) +
          ω + s.δ' D n + qE ≤ A * s.ĝ n * logInv (s.ĝ n) ^ q := by
  let u := max p (max D.p₀ D.q₀)
  let A := (M : ℝ) ^ 2 * B + M ^ 8 * (D.Cα₀ / f + D.Cα₁ / f) + B + D.A₁
  have ha := D.A₁_pos
  have h₀ := D.Cα₀_pos
  have h₁ := D.Cα₁_pos
  obtain ⟨γ₀,hγ₀,hγ₁,H⟩ := (forSmall_depth_and_tail D hL hδ).and
    (forSmall_basic D hp hq hq' one_pos 0)
  refine ⟨A + 2 * K * (D.A₁ + 1), by unfold A; positivity, u + 1, γ₀,hγ₀,hγ₁,?_⟩
  intro γ hγ hγ' s C hs hCL hM n hn N₀ d hd R hr₀ hr₁ t τ ω qE ht hω he
  obtain ⟨hnm,_,_,hmono,_⟩ := H γ hγ hγ' hs
  obtain ⟨hx, hdx, htail⟩ := hnm hCL n hn N₀ d hd
  let x := logInv (s.ĝ n)
  let g := s.ĝ n
  let y := g * x ^ u
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hg : 0 < g := hs.ĝ_pos n hn
  have hy : 0 < y := by unfold y; positivity
  have hu : D.p₀ ≤ u := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu' : D.q₀ ≤ u := le_trans (le_max_right _ _) (le_max_right _ _)
  have hgy : g ≤ y := le_mul_of_one_le_right hg.le (Real.one_le_rpow hx (hp.le.trans hu))
  have hpow (z : ℝ) (hz : 0 ≤ z) {p' : ℝ} (hu : p' ≤ u) :
      z * g * x ^ p' ≤ z * y := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx hu) hg.le) hz
  have heps (j) (hj : j ≤ n) : s.δ' D j ≤ D.A₁ * y := by
    have hₓ := hx.trans (hs.logInv_le hj hn)
    have hₘ := hmono j n hj hn
    rw [hs.ε_eq j (hj.trans hn),hs.ε_eq n hn,mul_assoc,mul_assoc] at hₘ
    have hₘ' := le_of_mul_le_mul_left hₘ D.A₀_pos
    unfold StepNumbers.δ'
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hₘ'.trans ?_)) ha.le
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hₓ D.p₁_lt.le)
        (hs.ĝ_pos j (hj.trans hn)).le
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hu) hg.le
  have hrad : R.ρ₀ n + R.ρ₁ n ≤ (D.Cα₀ / f + D.Cα₁ / f) * y := by
    rw [hr₀,hr₁,show s.α₀ n = D.Cα₀ * g * x ^ D.q₀ from hs.α₀_eq n hn,
      show s.α₁ n = D.Cα₁ * g * x ^ D.q₁ from hs.α₁_eq n hn,hq',add_mul,
      div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact add_le_add (div_le_div_of_nonneg_right (hpow _ h₀.le hu') hf.le)
      (div_le_div_of_nonneg_right (hpow _ h₁.le hu') hf.le)
  have hw : Real.exp (-(δ * C.R n)) ≤ y := htail.trans hgy
  have hfirst : (M : ℝ) ^ 2 * (t + τ) + (M : ℝ) ^ 8 * (R.ρ₀ n + R.ρ₁ n) +
      ω + s.δ' D n ≤ A * y := by
    unfold A
    rw [add_mul,add_mul,add_mul,mul_assoc ((M : ℝ) ^ 2),mul_assoc ((M : ℝ) ^ 8)]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ht.trans (hpow _ hB (le_max_left _ _))) (by positivity))
      (mul_le_mul_of_nonneg_left hrad (by positivity)))
      (hω.trans (mul_le_mul_of_nonneg_left hw hB))) (heps n le_rfl)
  obtain ⟨j,hj,hE⟩ := he
  have hlast : qE ≤ K * (2 * x) * (D.A₁ * y + y) := by
    refine hE.trans (mul_le_mul ?_ (add_le_add (heps j hj) hw) ?_ (by positivity))
    · exact mul_le_mul_of_nonneg_left (by unfold x; linarith only [hx,hdx]) hK
    · have := hs.ĝ_pos j (hj.trans hn)
      have := one_pos.trans_le (hx.trans (hs.logInv_le hj hn))
      unfold StepNumbers.δ'
      positivity
  have hAy : 0 ≤ A * y := by unfold A; positivity
  rw [hM,Real.rpow_add_one hx₀.ne']
  refine (add_le_add (hfirst.trans (le_mul_of_one_le_right hAy hx)) hlast).trans_eq ?_
  unfold y g x
  ring

/-- The factor bound `ν_m` of the anchor paragraph of
`lem:component-rotation`, with the slower of the two exponential rates. -/
theorem anchor_decay_of_bounds {L M R h m : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    {δ C b br ε B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hb : 0 ≤ b + br)
    (he : 0 ≤ ε) (hB : b + br + 2 * ε ≤ B) :
    C * ((b + br) * Real.exp (-(δ / 4 * (L * M * R : ℝ))) +
      2 * Real.exp (-(δ / 32 * (L * M * R : ℝ))) * ε) * oldLayerDecay L h m ≤
        C * B * Real.exp (-(δ / 32 * R)) * oldLayerDecay L h m := by
  have hLM : (1 : ℝ) ≤ L * (M : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hL) (Nat.one_le_cast.2 hM)
  have hR := le_mul_of_one_le_left (Nat.cast_nonneg R) hLM
  have he₁ := Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul (show δ / 32 ≤ δ / 4 by linarith) hR (Nat.cast_nonneg R) (by positivity)))
  have he₂ := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hR
    (by positivity : 0 ≤ δ / 32)))
  refine mul_le_mul_of_nonneg_right ?_ (oldLayerDecay_nonneg ..)
  rw [mul_assoc C B]
  apply mul_le_mul_of_nonneg_left _ hC
  have h := mul_le_mul_of_nonneg_right hB (Real.exp_pos (-(δ / 32 * R))).le
  linarith only [h,mul_le_mul_of_nonneg_left he₁ hb,mul_le_mul_of_nonneg_right he₂ he]

end CoreLean.WilsonLoop.ComponentRotation

end
