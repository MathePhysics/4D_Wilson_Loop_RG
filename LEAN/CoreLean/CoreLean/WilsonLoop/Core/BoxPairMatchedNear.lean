module

public import CoreLean.WilsonLoop.Core.BoxPairBackgroundNear
public import CoreLean.WilsonLoop.Core.BoxPairMatched
public import CoreLean.WilsonLoop.Lattice.ForestGaugeMatchMove

/-!
# The representative `F^d` of the box at a pair is near the averages — `prop:first-configuration`

For a configuration `𝐔` near a gauge field `U`, with `M^n(𝐔) = e^{iB'}V` on the bonds of `T^{(n)}`
in a component `X`, `V = M^n(U)` and `‖B'‖_∞ ≤ ε`, the field `F^d` of `def:chain-fields`, the
representative of `F = e^{iB(B')}V` with `F^d = M^n(𝐔)` on `𝗀_Λ`, is `e^{iE°}M^n(𝐔)` with a small
`E°` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:first-configuration`).

The Core gives `‖E°‖ ≤ 2(B₈M⁶ + 401M)ε ≤ 4B₈M⁶ε`: `‖B(B')‖ ≤ B₈M⁶ε` by `prop:free-data`(iii), and
`‖d^{±1} - 1‖ ≤ 200Mε`, since `F = V` on `𝗀_Λ`.  The latter needs that the lines of `𝗀_Λ` are those
of `prop:free-data`.  In Lean the function `B(B')` vanishes on the lines of the direction `0`, and
`𝗀_Λ` is formed in the coordinates of a symmetry `h`.  So the bound of `B(B')` on the lines is an
argument here: it is zero for `h = 1`, and in general it is that of `B(B')`, which costs a factor
`M`.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.isMoveOn_boxPairMatchedField`: `F^d = e^{iE°}M^n(𝐔)`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsFreeDataConstants.exists_isMoveOn_boxPairMatchedField`:
  the same for a component of a label, with `‖E°‖ ≤ 6400 B₈ M^p ε`, `p = 6` for `h = 1` and `p = 7`
  in general.

## References

* Core, `prop:first-configuration` (the proof), `def:chain-fields`, `prop:free-data`(iii).
-/

public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The heights of the forest of the entry bonds**: for a box with at most `ℓ` points on a side
they are less than `ℓ`, the distance to the point at which the line enters. -/
theorem entryLinesForestOfEqBox_height_lt {m : ℕ} [NeZero m] (h : LatticeSymm m)
    {Q : Finset (Site m)} {x₀ : Site m} {ℓv : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m)
    (hQ : Q = Cubes.box x₀ ℓv) {ℓ : ℕ} (hℓ' : ∀ μ, ℓv μ ≤ ℓ) {x : Site m} (hx : x ∈ Q) :
    (entryLinesForestOfEqBox h hℓ hQ).height x < ℓ := by
  have hx' : h.site x ∈ Cubes.box
      (h.site (x₀ + fun μ ↦ if h.sign μ then 0 else ((ℓv μ - 1 : ℕ) : ZMod m)))
      (ℓv ∘ h.perm.symm) := by
    rw [← h.image_site_box, h.site_mem_image_site, ← hQ]
    exact hx
  simp only [Cubes.mem_box, Cubes.mem_arc] at hx'
  exact (hx' 0).trans_le (hℓ' _)

namespace CubeTestParams

variable {C : CubeSystem} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ}
  {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s₀ : ℝ} {h : LatticeSymm (C.cellNum n)}
  {z : BoxPairCentre C n G}

/-- **`F^d` is a small move of `M^n(𝐔)`** (Core, the proof of `prop:first-configuration`, the bound
of `E°`): let `W = e^{iB'}V` on the bonds of `T^{(n)}` in `Z`, with values of `B'` in `𝔤^c` and
`‖B'‖_∞ ≤ ε`, and let the function `B(B')` of `prop:free-data`(iii) be at most `g ≥ ε` on the lines
`𝗀_Λ`.  For `s ≥ 400 M g` which is at least the bound of `B(B')`, `2048 s ≤ 1`, the field `F^d` is
`e^{iE°}W` on the bonds in `Z`, with values of `E°` in `𝔤^c` and `‖E°‖ ≤ 8 s`. -/
theorem isMoveOn_boxPairMatchedField (hR : C.IsFreeDataRegion n hn Z Λ)
    (hf : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s₀ z.outer z.outer z.outerRadius z.outerBound Bf)
    {W : Config N (C.cellNum n)} {ε : ℝ} (hε₀ : 0 ≤ ε) (hεr : ε ≤ z.outerRadius)
    (hW : G.IsMoveOn (C.bondsWithin n hn Z) z.outer.toConfig ε W) {g s : ℝ} (hεg : ε ≤ g)
    (hg : ∀ B', ‖B'‖ ≤ z.outerRadius → ∀ c : C.bondsMeeting n hn Λ,
      c.1 ∈ entryLines h ((C.cells n hn).pointsIn Λ) →
        ‖(P.freeDataFamily 𝔱 n hn Z Λ s₀ z.outer z.outer z.outerRadius z.outerBound B' c :
          Mat)‖ ≤ g)
    (hβs : z.outerBound ≤ s) (hgs : 400 * C.M * g ≤ s) (hs : 2048 * s ≤ 1) :
    G.IsMoveOn (C.bondsWithin n hn Z) W (8 * s) (P.boxPairMatchedField 𝔱 n hn Z Λ s₀ h z W) := by
  have hg₀ : 0 ≤ g := hε₀.trans hεg
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hgs' : g ≤ s := by nlinarith
  have hfam := isFreeDataFamily_freeDataFamily hf
  set Bf := P.freeDataFamily 𝔱 n hn Z Λ s₀ z.outer z.outer z.outerRadius z.outerBound with hBf
  obtain ⟨B', hB'ε, hWB⟩ := hW.exists_form P.hG hε₀
  -- the function `B(B')` at the outer part of the form
  have hout : C.outerBonds n hn Z Λ ⊆ C.bondsWithin n hn Z := sdiff_subset
  set Bo : C.outerBonds n hn Z Λ → lieCSubmodule P.hG := fun c ↦ B' ⟨c.1, hout c.2⟩ with hBo
  have hBoε : ‖Bo‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε₀).2 fun c ↦ (norm_le_pi_norm B' _).trans hB'ε
  have hrows : P.boxPairRows n hn Z Λ z W = Bo := boxPairRows_of_eq_expU
    (fun c ↦ ((norm_le_pi_norm Bo c).trans (hBoε.trans (hεg.trans hgs'))).trans_lt
      (by linarith [Real.log_two_gt_d9])) fun c ↦ hWB ⟨c.1, hout c.2⟩
  -- the two forms
  set X' : Form1 N (C.cellNum n) := fun μ x ↦
    if hb : (μ, x) ∈ C.bondsWithin n hn Z then (B' ⟨(μ, x), hb⟩ : Mat) else 0 with hX'def
  set X : Form1 N (C.cellNum n) := fun μ x ↦
    if hb : (μ, x) ∈ C.bondsMeeting n hn Λ then (Bf Bo ⟨(μ, x), hb⟩ : Mat) else X' μ x with hXdef
  have hsub : C.bondsMeeting n hn Λ ⊆ C.bondsWithin n hn Z := hR.bondsMeeting_subset_bondsWithin
  have hX' (b) (hb : b ∈ C.bondsWithin n hn Z) : X' b.1 b.2 ∈ G.lieC ∧ ‖X' b.1 b.2‖ ≤ ε := by
    simp only [hX'def, Prod.mk.eta, hb, dite_true]
    exact ⟨(B' _).2, (norm_le_pi_norm B' _).trans hB'ε⟩
  have hX (b) (hb : b ∈ C.bondsWithin n hn Z) : X b.1 b.2 ∈ G.lieC ∧ ‖X b.1 b.2‖ ≤ s := by
    by_cases h₁ : b ∈ C.bondsMeeting n hn Λ
    · simp only [hXdef, Prod.mk.eta, h₁, dite_true]
      exact ⟨(Bf Bo _).2, ((norm_le_pi_norm (Bf Bo) _).trans
        (hfam.norm_le Bo (hBoε.trans hεr))).trans hβs⟩
    · simp only [hXdef, Prod.mk.eta, h₁, dite_false]
      exact ⟨(hX' b hb).1, (hX' b hb).2.trans (hεg.trans hgs')⟩
  have hW' (b) (hb : b ∈ C.bondsWithin n hn Z) :
      W b.1 b.2 = moveC z.outer.toConfig X' b.1 b.2 := by
    simp only [moveC, hX'def, Prod.mk.eta, hb, dite_true]
    exact hWB ⟨b, hb⟩
  have hF (b) (hb : b ∈ C.bondsWithin n hn Z) :
      P.boxPairField 𝔱 n hn Z Λ s₀ z W b.1 b.2 = moveC z.outer.toConfig X b.1 b.2 := by
    by_cases h₁ : b ∈ C.bondsMeeting n hn Λ
    · simp only [boxPairField, moveC, hXdef, Prod.mk.eta, h₁, dite_true, hrows]
      rfl
    · simp only [boxPairField, hW' b hb, moveC, hXdef, Prod.mk.eta, h₁, dite_false]
  -- the forest of the entry bonds
  obtain ⟨x₀, ℓv, hℓ, hℓ100, hbox⟩ := hR.exists_pointsIn_eq_box_le
  set T := entryLinesForestOfEqBox h hℓ hbox
  have hTm (b) (hb : b ∈ (entryLines h ((C.cells n hn).pointsIn Λ) :
      Set (Fin 4 × Site (C.cellNum n)))) : b ∈ C.bondsMeeting n hn Λ :=
    Scales.entryLines_pointsIn_subset_bondsMeeting _ _ (mem_coe.1 hb)
  have hd : P.boxPairMatch 𝔱 n hn Z Λ s₀ h z W = forestMatch (n := C.cellNum n)
      (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
      (entryLines h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n)))
      (moveC z.outer.toConfig X) (moveC z.outer.toConfig X') :=
    forestMatch_congr T (fun b hb ↦ hF b (hsub (hTm b hb))) fun b hb ↦ hW' b (hsub (hTm b hb))
  rintro ⟨μ, x⟩ hb
  obtain ⟨E, hE, hEn, hEe⟩ := T.exists_forestMatch_smul_moveC_eq (D := 100 * C.M) P.hG z.outer
    (fun x hx ↦ entryLinesForestOfEqBox_height_lt h hℓ hbox hℓ100 (mem_coe.1 hx)) hg₀
    (X := X) (X' := X') (fun b hb ↦ ⟨(hX b (hsub (hTm b hb))).1, by
      simp only [hXdef, Prod.mk.eta, hTm b hb, dite_true]
      exact hg Bo (hBoε.trans hεr) ⟨b, hTm b hb⟩ (mem_coe.1 hb)⟩)
    (fun b hb ↦ (hX' b (hsub (hTm b hb))).imp_right hεg.trans') (s := s)
    (by push_cast; linarith) hs (hX _ hb) ((hX' _ hb).imp_right (hεg.trans hgs').trans')
  refine ⟨E, hE, hEn, ?_⟩
  rw [hW' _ hb, ← hEe, boxPairMatchedField, GaugeTransform.smul_apply, GaugeTransform.smul_apply,
    hF _ hb, hd]
  rfl

end CubeTestParams

/-- **`F^d` is a small move of `M^n(𝐔)`, for a component of a label** (Core, the proof of
`prop:first-configuration`, the bound of `E°`): let `c₉`, `B₈` be numbers of `prop:free-data`. There
is `c > 0` such that for a small and old component `X` of a label, `ε > 0` with `M^{16} ε ≤ c` and
`M⁵ R_n ε ≤ c`, a gauge field `V` whose plaquettes in `X` are at most `ε`, and a configuration `W`
which is `e^{iB'}V` on the bonds of `T^{(n)}` in `X` with values of `B'` in `𝔤^c` and `‖B'‖_∞ ≤ ε`,
the field `F^d` is `e^{iE°}W` on these bonds, with values of `E°` in `𝔤^c` and `‖E°‖ ≤ 6400 B₈ M^p
ε`.  Here `p = 6`, as in the Core, if the coordinates of the box are the given ones (`R = 1`), and
`p = 7` in general: then the lines on which `B(B')` vanishes are not those of `𝗀_Λ`. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_isMoveOn_boxPairMatchedField [NeZero N]
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {eMc : ℕ} {c₉ B₈ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (ρ B₆ : ℝ) (W : Config N (C.cellNum n)),
      G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) V.toConfig ε W →
      ∀ p : ℕ, 6 ≤ p → (p = 6 → R = 1) →
      G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) W
        (6400 * B₈ * (C.M : ℝ) ^ p * ε)
        (𝔫.cubeTest.boxPairMatchedField 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) W) := by
  have hB₈ := hc.one_le
  have hc₉ := hc.pos
  refine ⟨min (c₉ / (2 * B₈)) (1 / (2048 * (800 * B₈))), by positivity, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P X hX ε hε h16 h5 V hV R ρ B₆ W hW p hp hpR
  have h₁ : min (c₉ / (2 * B₈)) (1 / (2048 * (800 * B₈))) * (2 * B₈) ≤ c₉ :=
    (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have h₂ : min (c₉ / (2 * B₈)) (1 / (2048 * (800 * B₈))) * (2048 * (800 * B₈)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set c := min (c₉ / (2 * B₈)) (1 / (2048 * (800 * B₈)))
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hfree := (hc.property C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ 𝔫.𝔱 n ℓ.ord_le hX.one_le _ _
    hX.isFreeDataRegion V V (2 * ε) (GField.self_mem_extensions _ V) (hV.mono (by linarith))
    (by nlinarith) (by nlinarith)).holomorphic
  rw [← h𝔫.cubeTest_eq] at hfree
  have hfam := CubeTestParams.isFreeDataFamily_freeDataFamily hfree
  -- for `p > 7` the bound is weaker than for `p = 7`
  wlog hp7 : p ≤ 7 generalizing p
  · refine (this 7 (by norm_num) (by norm_num) le_rfl).mono subset_rfl ?_
    have := pow_le_pow_right₀ hM (not_le.1 hp7).le
    gcongr
  have hp16 : (C.M : ℝ) ^ p ≤ (C.M : ℝ) ^ 16 := pow_le_pow_right₀ hM (by omega)
  have h6p : (C.M : ℝ) ^ 6 ≤ (C.M : ℝ) ^ p := pow_le_pow_right₀ hM hp
  have h1p : (C.M : ℝ) ≤ (C.M : ℝ) ^ p := le_self_pow₀ hM (by omega)
  have e : 6400 * B₈ * (C.M : ℝ) ^ p * ε = 8 * (800 * B₈ * (C.M : ℝ) ^ p * ε) := by ring
  have hs : 2048 * (800 * B₈ * (C.M : ℝ) ^ p * ε) ≤ 1 := by
    calc 2048 * (800 * B₈ * (C.M : ℝ) ^ p * ε) = ((C.M : ℝ) ^ p * ε) * (2048 * (800 * B₈)) := by
          ring
      _ ≤ c * (2048 * (800 * B₈)) := by
          gcongr
          exact (mul_le_mul_of_nonneg_right hp16 hε.le).trans h16
      _ ≤ 1 := h₂
  have hβs : B₈ * (C.M : ℝ) ^ 6 * (2 * ε) ≤ 800 * B₈ * (C.M : ℝ) ^ p * ε := by
    calc B₈ * (C.M : ℝ) ^ 6 * (2 * ε) = 2 * (B₈ * (C.M : ℝ) ^ 6 * ε) := by ring
      _ ≤ 800 * (B₈ * (C.M : ℝ) ^ p * ε) := by gcongr; norm_num
      _ = 800 * B₈ * (C.M : ℝ) ^ p * ε := by ring
  rw [e]
  rcases hp.eq_or_lt with rfl | hp'
  · -- in the given coordinates the function vanishes on the lines
    refine CubeTestParams.isMoveOn_boxPairMatchedField
      (z := ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) hX.isFreeDataRegion hfree hε.le
      (by change ε ≤ 2 * ε; linarith) hW (g := ε) le_rfl (fun B' hB' c hcl ↦ ?_) hβs ?_ hs
    · rw [hpR rfl, ← LatticeSymm.linearPart_one, LatticeSymm.ofSignedPerm_linearPart rfl,
        Scales.entryLines_one] at hcl
      have h₀ := hfam.eq_zero_of_mem_entryBonds B' hB' c hcl
      exact (norm_eq_zero.2 (congrArg Subtype.val h₀)).trans_le hε.le
    · calc 400 * (C.M : ℝ) * ε ≤ 800 * (1 * (C.M : ℝ) ^ 6 * ε) := by
            rw [one_mul]; nlinarith [mul_le_mul_of_nonneg_right h1p hε.le]
        _ ≤ 800 * (B₈ * (C.M : ℝ) ^ 6 * ε) := by gcongr
        _ = 800 * B₈ * (C.M : ℝ) ^ 6 * ε := by ring
  · obtain rfl : p = 7 := by omega
    refine CubeTestParams.isMoveOn_boxPairMatchedField
      (z := ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε V) hX.isFreeDataRegion hfree hε.le
      (by change ε ≤ 2 * ε; linarith) hW (g := B₈ * (C.M : ℝ) ^ 6 * (2 * ε)) ?_
      (fun B' hB' c _ ↦ (norm_le_pi_norm _ c).trans (hfam.norm_le B' hB')) hβs (by
        rw [show 800 * B₈ * (C.M : ℝ) ^ 7 * ε = 400 * C.M * (B₈ * (C.M : ℝ) ^ 6 * (2 * ε)) by
          ring]) hs
    have : 1 ≤ B₈ * (C.M : ℝ) ^ 6 := one_le_mul_of_one_le_of_one_le hB₈ (one_le_pow₀ hM)
    nlinarith

end CoreLean.WilsonLoop
