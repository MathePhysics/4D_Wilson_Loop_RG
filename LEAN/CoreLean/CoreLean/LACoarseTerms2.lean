module

public import CoreLean.RemJacQuad
public import CoreLean.LABprimeTransport
public import CoreLean.LACoarseTerms

@[expose] public section

/-! # The gauge-fixing and Jacobian terms at corresponding coarse sites

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The data `B'` agree on a box of the radius `r`
about corresponding sites when the configurations, the forms, and the frames agree on the box of the radius
`r + 16h + 4` (`BprimeW_corr_box`, from `BprimeW_corr` at each site). So the gauge-fixing term at a site `y` of
`T^{(n+1)}` with `y ∈ Γ_{n+1}` in both lattices or in neither (`gaugeYW_corr`, `gaugeTerm_agree` at `up y`), and the
Jacobian terms at corresponding coarse and fine bonds (`jacRW_corr_inl`, `jacRW_corr_inr`), agree.
* `BprimeW_corr_box`, `gaugeTerm_agree₂`, `gaugeYW_corr`, `jacRW_corr_inl`, `jacRW_corr_inr`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages RetainedGauge

variable {N : ℕ} [NeZero N] {h m k j m' k' : ℕ}

/-- **`B'` of the frame on a box** of the radius `r` about corresponding sites. -/
theorem BprimeW_corr_box {σ : Equiv.Perm (Fin 4)} (hj : j < k) (hj' : j < k') (cset : Finset (Fin 4 × CoarseL h m k j))
    (bset : Finset (Fin 4 × FineL h m k j)) (cset' : Finset (Fin 4 × CoarseL h m' k' j))
    (bset' : Finset (Fin 4 × FineL h m' k' j)) (rM : ℝ) (W : Config N (nn h m k j)) (W' : Config N (nn h m' k' j))
    (B : Form1 N (nn h m k j)) (B' : Form1 N (nn h m' k' j)) (z : Site (nn h m k j)) (z' : Site (nn h m' k' j))
    (r R : ℕ) (hR : r + 16 * h + 4 ≤ R)
    (hRn : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m k j : ℤ)) (hRn' : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m' k' j : ℤ))
    (hV : AgreeP σ W W' z z' R)
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs z' (v ∘ σ.symm)) = B ν (ofs z v))
    (hstar : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      ((σ ν, ofs z' (v ∘ σ.symm)) ∈ bStarW cset' bset' ↔ (ν, ofs z v) ∈ bStarW cset bset))
    (hcO : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ ((r + 8 * h + 2 : ℕ) : ℤ)) → ∀ μ,
      (∃ c ∈ cset, cb h m k j c = (μ, ofs z u)) ↔ (∃ c' ∈ cset', cb h m' k' j c' = (σ μ, ofs z' (u ∘ σ.symm)))) :
    ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (r : ℤ)) → ∀ μ,
      BprimeW cset' bset' rM W' B' (σ μ) (ofs z' (u ∘ σ.symm)) = BprimeW cset bset rM W B μ (ofs z u) := by
  intro u hu μ
  have hsum : ∀ (v : Fin 4 → ℤ) (a : ℕ), (∀ i, |v i| ≤ (a : ℤ)) → a + r ≤ R → ∀ i, |(u + v) i| ≤ (R : ℤ) :=
    fun v a hv har i => by
      have h1 := hu i
      have h2 := hv i
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (by push_cast at h2 har ⊢; omega)
  refine BprimeW_corr hj hj' cset bset cset' bset' rM W W' B B' μ (ofs z u) (ofs z' (u ∘ σ.symm)) (16 * h + 4) le_rfl hRn hRn'
    (hV.shift u (16 * h + 4) fun i => by have := hu i; push_cast; omega) (fun v hv ν => ?_) (fun v hv ν => ?_)
    (fun w hw μ => ?_)
  · rw [ofs_ofs, ofs_ofs]; exact hB _ (hsum v (16 * h + 4) hv (by omega)) ν
  · rw [ofs_ofs, ofs_ofs]; exact hstar _ (hsum v (16 * h + 4) hv (by omega)) ν
  · rw [ofs_ofs, ofs_ofs]
    refine hcO _ (fun i => ?_) μ
    have h1 := hu i
    have h2 := hw i
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (by push_cast at h2 ⊢; omega)

/-- **`gaugeTerm_agree` for two numbers `h` equal as numbers.** -/
lemma gaugeTerm_agree₂ {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (hV : AgreeP σ V V' y y' R) {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs y' (v ∘ σ.symm)) = B ν (ofs y v)) (hh hh' : ℕ)
    (hhh : hh' = hh) (hR : 4 * hh + 1 ≤ R)
    (hg : σ = 1 ∨ GoodAt V y hh ∧ GoodAt (AverageHolo.moveC V B) y hh) :
    gaugeTerm V' B' y' hh' = gaugeTerm V B y hh := by
  subst hhh
  exact gaugeTerm_agree hV hB hh' hR hg

/-- **The gauge-fixing terms at corresponding sites of `T^{(n+1)}`.** -/
theorem gaugeYW_corr {σ : Equiv.Perm (Fin 4)} {S S' : SeqDom} {n : ℕ} (hhh : hS S' = hS S)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (cset' : Finset (Fin 4 × CoarseL (hS S') S'.mT S'.k n)) (bset' : Finset (Fin 4 × FineL (hS S') S'.mT S'.k n))
    (rM : ℝ) (W : Config N (nn (hS S) S.mT S.k n)) (W' : Config N (nn (hS S') S'.mT S'.k n)) (g : ℝ)
    (y : Site (nn (hS S) S.mT S.k (n + 1))) (y' : Site (nn (hS S') S'.mT S'.k (n + 1)))
    (A : Form1 N (nn (hS S) S.mT S.k n)) (A' : Form1 N (nn (hS S') S'.mT S'.k n)) {R : ℕ}
    (hΓ : levelPoint S' (n + 1) y' ∈ S'.Γ (n + 1) ↔ levelPoint S (n + 1) y ∈ S.Γ (n + 1))
    (hV : AgreeP σ W W' (up (hS S) S.mT S.k n y) (up (hS S') S'.mT S'.k n y') R) (hR : 4 * hS S + 1 ≤ R)
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      BprimeW cset' bset' rM W' ((g : ℂ) • A') (σ ν) (ofs (up (hS S') S'.mT S'.k n y') (v ∘ σ.symm)) =
        BprimeW cset bset rM W ((g : ℂ) • A) ν (ofs (up (hS S) S.mT S.k n y) v))
    (hg : σ = 1 ∨ GoodAt W (up (hS S) S.mT S.k n y) (hS S) ∧
      GoodAt (AverageHolo.moveC W (BprimeW cset bset rM W ((g : ℂ) • A))) (up (hS S) S.mT S.k n y) (hS S)) :
    gaugeYW S' n cset' bset' rM W' g y' A' = gaugeYW S n cset bset rM W g y A := by
  unfold gaugeYW
  by_cases hy : levelPoint S (n + 1) y ∈ S.Γ (n + 1)
  · rw [if_pos (hΓ.2 hy), if_pos hy]
    exact gaugeTerm_agree₂ hV hB (hS S) (hS S') hhh hR hg
  · rw [if_neg (fun h' => hy (hΓ.1 h')), if_neg hy]

/-- **The Jacobian terms at a corresponding coarse bond** (`Sum.inl`). -/
theorem jacRW_corr_inl {σ : Equiv.Perm (Fin 4)} {GG : GaugeGroup N} (hG : GG.LieInput) (cset : Finset (Fin 4 × CoarseL h m k j))
    (bset : Finset (Fin 4 × FineL h m k j)) (cset' : Finset (Fin 4 × CoarseL h m' k' j))
    (bset' : Finset (Fin 4 × FineL h m' k' j)) (rM : ℝ) (W : Config N (nn h m k j)) (W' : Config N (nn h m' k' j))
    (g : ℝ) (c : Fin 4 × CoarseL h m k j) (c' : Fin 4 × CoarseL h m' k' j) (hc1 : c'.1 = σ c.1)
    (hcs : c' ∈ cset' ↔ c ∈ cset) (hV : AgreeP σ W W' (cm h m k j c) (cm h m' k' j c') (7 * h + 2))
    (hRn : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m k j : ℤ)) (hRn' : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m' k' j : ℤ))
    (A : Form1 N (nn h m k j)) (A' : Form1 N (nn h m' k' j))
    (hC : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((7 * h + 2 : ℕ) : ℤ)) → ∀ ν,
      CmapW cset' bset' W' ((g : ℂ) • A') (σ ν) (ofs (cm h m' k' j c') (v ∘ σ.symm)) =
        CmapW cset bset W ((g : ℂ) • A) ν (ofs (cm h m k j c) v)) :
    jacRW hG cset' bset' rM W' g (Sum.inl c') A' = jacRW hG cset bset rM W g (Sum.inl c) A :=
  JcW_agree hG cset cset' rM c c' hc1 hcs hV hRn hRn' hC

/-- **The Jacobian terms at a corresponding fine bond** (`Sum.inr`). -/
theorem jacRW_corr_inr {GG : GaugeGroup N} (hG : GG.LieInput) (cset : Finset (Fin 4 × CoarseL h m k j))
    (bset : Finset (Fin 4 × FineL h m k j)) (cset' : Finset (Fin 4 × CoarseL h m' k' j))
    (bset' : Finset (Fin 4 × FineL h m' k' j)) (rM : ℝ) (W : Config N (nn h m k j)) (W' : Config N (nn h m' k' j))
    (g : ℝ) (b : Fin 4 × FineL h m k j) (b' : Fin 4 × FineL h m' k' j) (A : Form1 N (nn h m k j))
    (A' : Form1 N (nn h m' k' j))
    (hb : BprimeW cset' bset' rM W' ((g : ℂ) • A') b'.1 b'.2 = BprimeW cset bset rM W ((g : ℂ) • A) b.1 b.2) :
    jacRW hG cset' bset' rM W' g (Sum.inr b') A' = jacRW hG cset bset rM W g (Sum.inr b) A := by
  show Complex.log (detC hG (BprimeW cset' bset' rM W' ((g : ℂ) • A') b'.1 b'.2)) =
    Complex.log (detC hG (BprimeW cset bset rM W ((g : ℂ) • A) b.1 b.2))
  rw [hb]


end GridMaps
end CoreLean
