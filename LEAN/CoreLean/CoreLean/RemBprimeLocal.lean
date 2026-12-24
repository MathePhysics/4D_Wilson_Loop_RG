module

public import CoreLean.RemChartW
public import CoreLean.UnitFormLocal

@[expose] public section

/-! # The locality of `B'` at a configuration

`lem:remainder-local`(ii): "The value of `𝔟` at a bond depends on `A` within the distance `2La_n` of the bond only, by
the locality of `C` and `D̃`." At the central bond `b₀(c)` of `c ∈ c'`,
`B'(b₀(c)) = −(Lq_c)⁻¹LQ̃(B̃)(c) − (Lq_c)⁻¹D̃(CB̃)(c)` (`BprimeW_apply_central`); `(Lq_c)⁻¹` and `Q̃` read the configuration on
the bonds of `B¹(c)` (`qc_local`, `Qt_local`), `Q̃(c)` and `C̃(c)` read their argument there (`Qt_restrictC'`,
`unitLog_restrict`), and so does `D̃(c)` (`Dt_restrict'`). So `B'(b₀(c))` at `(W, B̃)` and `(W', B̃')` agree if `W = W'`
on the bonds of `B¹(c)` and the restrictions of `B̃` and of `CB̃` to `B¹(c)` agree (`BprimeW_central_congr`).
* `Ct_restrictC''`, `Dt_restrict'`, `BprimeW_central_congr`. -/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Room

variable {n : ℕ} [NeZero n] {h : ℕ}

/-- **`C̃(X)(c)` reads `X` on the bonds of `B¹(c)` only.** -/
lemma Ct_restrictC'' (hn : 4 * h + 2 ≤ n) (V : Config N n) (y : Site n) (μ : Fin 4) (X : Form1 N n) :
    Ct V X y μ h = Ct V (restrictC y h μ X) y μ h := by
  unfold Ct
  conv_lhs => rw [unitLog_restrict hn y μ V X, WalkFamilies.Qt_restrictC' hn V y μ X]

/-- **`D̃(X)(c)` reads `X` on the bonds of `B¹(c)` only.** -/
lemma Dt_restrict' (hn : 4 * h + 2 ≤ n) (V : Config N n) (y : Site n) (μ : Fin 4) (a : ℝ) {X X' : Form1 N n}
    (hX : restrictC y h μ X = restrictC y h μ X') : Dt V y μ h a X = Dt V y μ h a X' := by
  have hι : ∀ z, restrictC y h μ (iotaC V y μ h z) = iotaC V y μ h z := fun z =>
    restrictC_deltaB_bZero hn y μ _
  have e : ∀ z, Ct V (X - iotaC V y μ h z) y μ h = Ct V (X' - iotaC V y μ h z) y μ h := fun z => by
    rw [Ct_restrictC'' hn, restrictC_sub', hι, hX, ← hι z, ← restrictC_sub', ← Ct_restrictC'' hn, hι]
  unfold Dt WalkLocal.retainedDivergenceSelectedFixed
  by_cases hc : ∃! x, ‖x‖ ≤ a ∧ Ct V (X - iotaC V y μ h x) y μ h = x
  · have hc' : ∃! x, ‖x‖ ≤ a ∧ Ct V (X' - iotaC V y μ h x) y μ h = x := by simpa only [e] using hc
    rw [dif_pos hc, dif_pos hc']
    have s1 := Classical.choose_spec hc.exists
    have s2 := Classical.choose_spec hc'.exists
    exact hc.unique s1 ⟨s2.1, by rw [e]; exact s2.2⟩
  · have hc' : ¬ ∃! x, ‖x‖ ≤ a ∧ Ct V (X' - iotaC V y μ h x) y μ h = x := by simpa only [e] using hc
    rw [dif_neg hc, dif_neg hc']

end Room

variable {h m k j : ℕ}

/-- **`B'(b₀(c))` is local**: it agrees at `(W, B̃)` and `(W', B̃')` if `W = W'` on the bonds of `B¹(c)` and the
restrictions of `B̃|_{b'^*}` and of `CB̃` to `B¹(c)` agree. -/
theorem BprimeW_central_congr [NeZero (nn h m k j)] (hn : 4 * h + 2 ≤ nn h m k j) (hj : j < k)
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) (rM : ℝ)
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) {W W' : Config N (nn h m k j)} {B B' : Form1 N (nn h m k j)}
    (hW : ∀ ν z, BondBc (cm h m k j c) h c.1 ν z → W ν z = W' ν z)
    (hR : restrictC (cm h m k j c) h c.1 (restrictStarW cset bset B) =
      restrictC (cm h m k j c) h c.1 (restrictStarW cset bset B'))
    (hC : restrictC (cm h m k j c) h c.1 (CmapW cset bset W B) =
      restrictC (cm h m k j c) h c.1 (CmapW cset bset W' B'))
    (h0 : restrictStarW cset bset B (cb h m k j c).1 (cb h m k j c).2 =
      restrictStarW cset bset B' (cb h m k j c).1 (cb h m k j c).2) :
    BprimeW cset bset rM W B (cb h m k j c).1 (cb h m k j c).2 =
      BprimeW cset bset rM W' B' (cb h m k j c).1 (cb h m k j c).2 := by
  rw [BprimeW_apply_central hj cset bset rM W B hc, BprimeW_apply_central hj cset bset rM W' B' hc, h0]
  have hq : qinvW W c = qinvW W' c := by simp only [qinvW, qc_local hn hW]
  have hQ : Qt W (cm h m k j c) c.1 h (restrictStarW cset bset B) =
      Qt W' (cm h m k j c) c.1 h (restrictStarW cset bset B') := by
    rw [Qt_local hn hW, WalkFamilies.Qt_restrictC' hn, hR, ← WalkFamilies.Qt_restrictC' hn]
  have hD : Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B) =
      Dt W' (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W' B') := by
    rw [Dt_congr (fun B'' => unitLog_local hn hW B'') _ _, Dt_restrict' hn W' _ _ _ hC]
  rw [hq, hQ, hD]


/-- **`CB̃` at a bond is local**: off the central bonds it is `B̃|_{b'^*}`; at the central bond of `c' ∈ c'` it reads the
configuration on `B¹(c')` and `B̃|_{b'^*}` on `B¹(c')`. -/
theorem CmapW_congr_at [NeZero (nn h m k j)] (hn : 4 * h + 2 ≤ nn h m k j) (hj : j < k)
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    {W W' : Config N (nn h m k j)} {B B' : Form1 N (nn h m k j)} {ν : Fin 4} {z : FineL h m k j}
    (hb : restrictStarW cset bset B ν z = restrictStarW cset bset B' ν z)
    (hcen : ∀ c' ∈ cset, cb h m k j c' = (ν, z) →
      (∀ ν' z', BondBc (cm h m k j c') h c'.1 ν' z' → W ν' z' = W' ν' z') ∧
      restrictC (cm h m k j c') h c'.1 (restrictStarW cset bset B) =
        restrictC (cm h m k j c') h c'.1 (restrictStarW cset bset B')) :
    CmapW cset bset W B ν z = CmapW cset bset W' B' ν z := by
  by_cases hz : (ν, z) ∈ cb h m k j '' (cset : Set (Fin 4 × CoarseL h m k j))
  · obtain ⟨c', hc', he⟩ := hz
    obtain ⟨hW, hR⟩ := hcen c' hc' he
    have e1 : ν = (cb h m k j c').1 := by rw [he]
    have e2 : z = (cb h m k j c').2 := by rw [he]
    subst e1 e2
    simp only [CmapW, Pi.sub_apply, hmapW_apply_central hj cset _ _ hc', hb]
    rw [show qinvW W c' = qinvW W' c' by simp only [qinvW, qc_local hn hW], Qt_local hn hW,
      WalkFamilies.Qt_restrictC' hn, hR, ← WalkFamilies.Qt_restrictC' hn]
  · simp only [CmapW, Pi.sub_apply, hmapW_apply_not_central cset _ _ hz, hb]


omit [NeZero N] in
/-- Restrictions to `B¹(c)` agree when the forms agree on its bonds. -/
lemma restrictC_eq_of_agree {n : ℕ} [NeZero n] {y : Site n} {μ : Fin 4} {X X' : Form1 N n}
    (hX : ∀ ν z, BondBc y h μ ν z → X ν z = X' ν z) : restrictC y h μ X = restrictC y h μ X' := by
  funext ν z
  by_cases hb : BondBc y h μ ν z
  · rw [restrictC_of_bond hb, restrictC_of_bond hb, hX ν z hb]
  · rw [restrictC_of_not_bond hb, restrictC_of_not_bond hb]

/-- **The locality of `B'(b₀(c))`**: it agrees at `(W, B̃)` and `(W', B̃')` if the configurations agree on the bonds of
`B¹(c)` and of every `B¹(c')`, `c' ∈ c'`, whose central bond lies in `B¹(c)`, and `B̃|_{b'^*}` and `B̃'|_{b'^*}` agree
there and at `b₀(c)`. -/
theorem BprimeW_local_central [NeZero (nn h m k j)] (hn : 4 * h + 2 ≤ nn h m k j) (hj : j < k)
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) (rM : ℝ)
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) {W W' : Config N (nn h m k j)} {B B' : Form1 N (nn h m k j)}
    (hW : ∀ ν z, BondBc (cm h m k j c) h c.1 ν z → W ν z = W' ν z)
    (hB : ∀ ν z, BondBc (cm h m k j c) h c.1 ν z →
      restrictStarW cset bset B ν z = restrictStarW cset bset B' ν z)
    (h0 : restrictStarW cset bset B (cb h m k j c).1 (cb h m k j c).2 =
      restrictStarW cset bset B' (cb h m k j c).1 (cb h m k j c).2)
    (hnb : ∀ c' ∈ cset, BondBc (cm h m k j c) h c.1 (cb h m k j c').1 (cb h m k j c').2 →
      (∀ ν z, BondBc (cm h m k j c') h c'.1 ν z → W ν z = W' ν z) ∧
      (∀ ν z, BondBc (cm h m k j c') h c'.1 ν z →
        restrictStarW cset bset B ν z = restrictStarW cset bset B' ν z)) :
    BprimeW cset bset rM W B (cb h m k j c).1 (cb h m k j c).2 =
      BprimeW cset bset rM W' B' (cb h m k j c).1 (cb h m k j c).2 := by
  refine BprimeW_central_congr hn hj cset bset rM hc hW (restrictC_eq_of_agree hB) ?_ h0
  refine restrictC_eq_of_agree fun ν z hbz => CmapW_congr_at hn hj cset bset (hB ν z hbz) fun c' hc' he => ?_
  have hb' : BondBc (cm h m k j c) h c.1 (cb h m k j c').1 (cb h m k j c').2 := by rw [he]; exact hbz
  obtain ⟨h1, h2⟩ := hnb c' hc' hb'
  exact ⟨h1, restrictC_eq_of_agree h2⟩


/-- **The components of `CB̃` on `B¹(c)` are holomorphic** along a family, if `Q̃` and `(Lq_{c'})⁻¹` are at the bonds
`c' ∈ c'` whose central bonds lie in `B¹(c)`. -/
theorem CmapW_restrictC_analyticAt (hj : j < k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (W : E → Config N (nn h m k j)) (Bf : E → Form1 N (nn h m k j)) (p₀ : E) (hBf : AnalyticAt ℂ Bf p₀)
    (c : Fin 4 × CoarseL h m k j)
    (hQ : ∀ c' ∈ cset, (c' = c ∨ BondBc (cm h m k j c) h c.1 (cb h m k j c').1 (cb h m k j c').2) →
      ∀ B' : E → Form1 N (nn h m k j), AnalyticAt ℂ B' p₀ →
        AnalyticAt ℂ (fun p => Qt (W p) (cm h m k j c') c'.1 h (B' p)) p₀)
    (hq : ∀ c' ∈ cset, (c' = c ∨ BondBc (cm h m k j c) h c.1 (cb h m k j c').1 (cb h m k j c').2) →
      AnalyticAt ℂ (fun p => qinvW (W p) c') p₀) :
    AnalyticAt ℂ (fun p => restrictC (cm h m k j c) h c.1 (CmapW cset bset (W p) (Bf p))) p₀ := by
  classical
  have hR : AnalyticAt ℂ (fun p => restrictStarW cset bset (Bf p)) p₀ :=
    AnalyticAt.comp_of_eq (g := fun B => restrictStarL cset bset B) (f := Bf)
      ((restrictStarL cset bset).analyticAt _) hBf rfl
  have hcomp : ∀ ν z, AnalyticAt ℂ (fun p => restrictStarW cset bset (Bf p) ν z) p₀ := fun ν z =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FineL h m k j => Mat) z).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => FineL h m k j → Mat) ν)).analyticAt _ |>.comp hR
  -- `CB̃` restricted to `B¹(c)` is holomorphic, component by component
  refine analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun z => ?_
  by_cases hbz : BondBc (cm h m k j c) h c.1 ν z
  · simp only [restrictC_of_bond hbz]
    by_cases hz : (ν, z) ∈ cb h m k j '' (cset : Set (Fin 4 × CoarseL h m k j))
    · obtain ⟨c', hc', he⟩ := hz
      have e1 : ν = (cb h m k j c').1 := by rw [he]
      have e2 : z = (cb h m k j c').2 := by rw [he]
      subst e1 e2
      have hc'r : c' = c ∨ BondBc (cm h m k j c) h c.1 (cb h m k j c').1 (cb h m k j c').2 := Or.inr hbz
      simp only [CmapW, Pi.sub_apply, hmapW_apply_central hj cset _ _ hc']
      exact (hcomp _ _).sub ((hq c' hc' hc'r).clm_apply
        ((hQ c' hc' hc'r _ hR).const_smul (c := ((2 * h + 1 : ℕ) : ℂ))))
    · simp only [CmapW, Pi.sub_apply, hmapW_apply_not_central cset _ _ hz, sub_zero]
      exact hcomp ν z
  · simp only [restrictC_of_not_bond hbz]
    exact analyticAt_const

/-- **`B'(b₀(c))` along a family is holomorphic** given the holomorphy of `Q̃` and `(Lq_{c'})⁻¹` at `c` and at the `c'`
whose central bonds lie in `B¹(c)`, of `D̃` at `c`, and `‖CB̃(p₀)‖_c < a₇`. -/
theorem BprimeW_central_analyticAt [NeZero (nn h m k j)] (hn : 4 * h + 2 ≤ nn h m k j) (hj : j < k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) (rM : ℝ)
    (W : E → Config N (nn h m k j)) (Bf : E → Form1 N (nn h m k j)) (p₀ : E) (hBf : AnalyticAt ℂ Bf p₀)
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset)
    (hQ : ∀ c' ∈ cset, (c' = c ∨ BondBc (cm h m k j c) h c.1 (cb h m k j c').1 (cb h m k j c').2) →
      ∀ B' : E → Form1 N (nn h m k j), AnalyticAt ℂ B' p₀ →
        AnalyticAt ℂ (fun p => Qt (W p) (cm h m k j c') c'.1 h (B' p)) p₀)
    (hq : ∀ c' ∈ cset, (c' = c ∨ BondBc (cm h m k j c) h c.1 (cb h m k j c').1 (cb h m k j c').2) →
      AnalyticAt ℂ (fun p => qinvW (W p) c') p₀)
    (hD : ∀ B' : E → Form1 N (nn h m k j), AnalyticAt ℂ B' p₀ → normC (cm h m k j c) h c.1 (B' p₀) < a7 h rM →
      AnalyticAt ℂ (fun p => Dt (W p) (cm h m k j c) c.1 h (a7 h rM) (B' p)) p₀)
    (hC₀ : normC (cm h m k j c) h c.1 (CmapW cset bset (W p₀) (Bf p₀)) < a7 h rM) :
    AnalyticAt ℂ (fun p => BprimeW cset bset rM (W p) (Bf p) (cb h m k j c).1 (cb h m k j c).2) p₀ := by
  classical
  have hR : AnalyticAt ℂ (fun p => restrictStarW cset bset (Bf p)) p₀ :=
    AnalyticAt.comp_of_eq (g := fun B => restrictStarL cset bset B) (f := Bf)
      ((restrictStarL cset bset).analyticAt _) hBf rfl
  have hcomp : ∀ ν z, AnalyticAt ℂ (fun p => restrictStarW cset bset (Bf p) ν z) p₀ := fun ν z =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FineL h m k j => Mat) z).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => FineL h m k j → Mat) ν)).analyticAt _ |>.comp hR
  -- `CB̃` restricted to `B¹(c)` is holomorphic, component by component
  have hCr : AnalyticAt ℂ (fun p => restrictC (cm h m k j c) h c.1 (CmapW cset bset (W p) (Bf p))) p₀ :=
    CmapW_restrictC_analyticAt hj cset bset W Bf p₀ hBf c hQ hq
  have hrr : ∀ X : Form1 N (nn h m k j), restrictC (cm h m k j c) h c.1 (restrictC (cm h m k j c) h c.1 X) =
      restrictC (cm h m k j c) h c.1 X := fun X =>
    restrictC_eq_of_agree fun ν z hb => restrictC_of_bond hb X
  have hDr : AnalyticAt ℂ (fun p => Dt (W p) (cm h m k j c) c.1 h (a7 h rM)
      (restrictC (cm h m k j c) h c.1 (CmapW cset bset (W p) (Bf p)))) p₀ :=
    hD _ hCr (by rw [normC, hrr]; exact hC₀)
  have e : (fun p => BprimeW cset bset rM (W p) (Bf p) (cb h m k j c).1 (cb h m k j c).2) = fun p =>
      restrictStarW cset bset (Bf p) (cb h m k j c).1 (cb h m k j c).2 -
        qinvW (W p) c (((2 * h + 1 : ℕ) : ℂ) • Qt (W p) (cm h m k j c) c.1 h (restrictStarW cset bset (Bf p))) -
        qinvW (W p) c (Dt (W p) (cm h m k j c) c.1 h (a7 h rM)
          (restrictC (cm h m k j c) h c.1 (CmapW cset bset (W p) (Bf p)))) := by
    funext p
    rw [BprimeW_apply_central hj cset bset rM (W p) (Bf p) hc,
      Dt_restrict' hn (W p) _ _ _ (hrr (CmapW cset bset (W p) (Bf p))).symm]
  rw [e]
  have hcc : c = c ∨ BondBc (cm h m k j c) h c.1 (cb h m k j c).1 (cb h m k j c).2 := Or.inl rfl
  exact ((hcomp _ _).sub ((hq c hc hcc).clm_apply
    ((hQ c hc hcc _ hR).const_smul (c := ((2 * h + 1 : ℕ) : ℂ))))).sub ((hq c hc hcc).clm_apply hDr)

end RetainedUnit
end CoreLean
