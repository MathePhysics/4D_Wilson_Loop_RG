module

public import CoreLean.RemGauge
public import CoreLean.RemJacW
public import CoreLean.GridHol
public import CoreLean.LADtTransport

@[expose] public section

/-! # The coarse terms of `V_g` and `V_J` at corresponding sites of two lattices

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the gauge-fixing terms of `V_g` and the Jacobian
terms of `V_J` are formed at the sites and bonds of `T^{(n)}` from the averaged configuration and the data `B'` of the
unit maps. They are local:
* the configuration moved by a form agrees on a box where the configuration and the form agree (`moveC_agreeP`), so
  the gauge-fixing term `Σ_x aTerm(t(e^{iB}V; y, x) t(V; y, x)^{-1})`, which reads the transports along the block
  paths of the box of the radius `4h + 1` (`trans_agree`), agrees (`gaugeTerm_agree`);
* the derivative `K_c(B) = ∂_Y D̃(B + δ_cY)(c)` of the step at a coarse bond reads the form on the box of the radius
  `7h + 2` about `c₋` (`Dt_agree`, `deltaB_agree`), and `q_c` agrees (`qc_agree`); so `K_c` and the Jacobian
  `log det(1 − q_c^{-1}K_c)` agree at corresponding coarse bonds, central for coarse bonds of the frames in both
  lattices or in neither (`KcW_agree`, `JcW_agree`).
* `moveC_agreeP`, `gaugeTerm_agree`, `KcW_agree`, `JcW_agree`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths BlockPaths RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages

variable {N : ℕ} [NeZero N]

/-- **The configurations moved by agreeing forms agree.** -/
lemma moveC_agreeP {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (hV : AgreeP σ V V' y y' R) {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs y' (v ∘ σ.symm)) = B ν (ofs y v)) :
    AgreeP σ (AverageHolo.moveC V B) (AverageHolo.moveC V' B') y y' R := fun v hv μ => by
  show expU (Complex.I • B' (σ μ) (ofs y' (v ∘ σ.symm))) * V' (σ μ) (ofs y' (v ∘ σ.symm)) = expU (Complex.I • B μ (ofs y v)) * V μ (ofs y v)
  rw [hB v hv μ, hV v hv μ]

/-- **The gauge-fixing terms agree** for configurations and forms agreeing on the box of the radius `4h + 1`. -/
lemma gaugeTerm_agree {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (hV : AgreeP σ V V' y y' R) {B : Form1 N n} {B' : Form1 N n'}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs y' (v ∘ σ.symm)) = B ν (ofs y v)) (h : ℕ)
    (hR : 4 * h + 1 ≤ R) (hg : σ = 1 ∨ GoodAt V y h ∧ GoodAt (AverageHolo.moveC V B) y h) :
    gaugeTerm V' B' y' h = gaugeTerm V B y h := by
  unfold gaugeTerm
  refine (Equiv.sum_comp ((dirP σ).ptsEquiv h) _).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
  show (if offP h ((dirP σ).ptsP x) ≠ 0 then aTerm (RelativeAverage.trans (AverageHolo.moveC V' B') y' h ((dirP σ).ptsP x) *
      (RelativeAverage.trans V' y' h ((dirP σ).ptsP x))⁻¹) else 0) = _
  rw [trans_agreeP (moveC_agreeP hV hB) h hR (hg.imp id And.right) x, trans_agreeP hV h hR (hg.imp id And.left) x]
  have hoff : offP h ((dirP σ).ptsP x) ≠ 0 ↔ offP h x ≠ 0 := (dirP σ).offP_ptsP_ne_zero x
  simp only [hoff]

variable {h m k j m' k' : ℕ}

/-- **The derivatives `K_c` of the steps agree** at corresponding coarse bonds. -/
lemma KcW_agree {σ : Equiv.Perm (Fin 4)} (cset : Finset (Fin 4 × CoarseL h m k j)) (cset' : Finset (Fin 4 × CoarseL h m' k' j)) (rM : ℝ)
    {W : Config N (nn h m k j)} {W' : Config N (nn h m' k' j)} {B : Form1 N (nn h m k j)}
    {B' : Form1 N (nn h m' k' j)} (c : Fin 4 × CoarseL h m k j) (c' : Fin 4 × CoarseL h m' k' j)
    (hc1 : c'.1 = σ c.1) (hcs : c' ∈ cset' ↔ c ∈ cset)
    (hV : AgreeP σ W W' (cm h m k j c) (cm h m' k' j c') (7 * h + 2))
    (hRn : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m k j : ℤ)) (hRn' : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m' k' j : ℤ))
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((7 * h + 2 : ℕ) : ℤ)) → ∀ ν,
      B' (σ ν) (ofs (cm h m' k' j c') (v ∘ σ.symm)) = B ν (ofs (cm h m k j c) v)) :
    KcW cset' rM W' B' c' = KcW cset rM W B c := by
  unfold KcW DsetW
  by_cases hc : c ∈ cset
  · have hfun : (fun Y : Matrix (Fin N) (Fin N) ℂ => if c' ∈ cset' then
          Dt W' (cm h m' k' j c') c'.1 h (a7 h rM) (B' + deltaB (cb h m' k' j c') Y) else 0) =
        fun Y => if c ∈ cset then Dt W (cm h m k j c) c.1 h (a7 h rM) (B + deltaB (cb h m k j c) Y) else 0 := by
      funext Y
      rw [if_pos (hcs.2 hc), if_pos hc, hc1]
      refine Dt_agreeP hV h le_rfl hRn hRn' c.1 _ fun v hv ν => ?_
      show B' (σ ν) (ofs (cm h m' k' j c') (v ∘ σ.symm)) +
          deltaB (bZero (cm h m' k' j c') c'.1 h) Y (σ ν) (ofs (cm h m' k' j c') (v ∘ σ.symm)) =
        B ν (ofs (cm h m k j c) v) + deltaB (bZero (cm h m k j c) c.1 h) Y ν (ofs (cm h m k j c) v)
      rw [hB v hv ν, hc1, deltaB_agreeP σ (cm h m k j c) (cm h m' k' j c') c.1 h (7 * h + 2) (by omega) hRn hRn' Y v hv ν]
    exact congrArg (fun f => fderiv ℂ f 0) hfun
  · have hc' : c' ∉ cset' := fun h' => hc (hcs.1 h')
    simp only [if_neg hc, if_neg hc']

/-- **The Jacobian terms agree** at corresponding coarse bonds. -/
lemma JcW_agree {σ : Equiv.Perm (Fin 4)} {GG : GaugeGroup N} (hG : GG.LieInput) (cset : Finset (Fin 4 × CoarseL h m k j))
    (cset' : Finset (Fin 4 × CoarseL h m' k' j)) (rM : ℝ) {W : Config N (nn h m k j)}
    {W' : Config N (nn h m' k' j)} {B : Form1 N (nn h m k j)} {B' : Form1 N (nn h m' k' j)}
    (c : Fin 4 × CoarseL h m k j) (c' : Fin 4 × CoarseL h m' k' j) (hc1 : c'.1 = σ c.1) (hcs : c' ∈ cset' ↔ c ∈ cset)
    (hV : AgreeP σ W W' (cm h m k j c) (cm h m' k' j c') (7 * h + 2))
    (hRn : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m k j : ℤ)) (hRn' : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m' k' j : ℤ))
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((7 * h + 2 : ℕ) : ℤ)) → ∀ ν,
      B' (σ ν) (ofs (cm h m' k' j c') (v ∘ σ.symm)) = B ν (ofs (cm h m k j c) v)) :
    JcW hG cset' rM W' B' c' = JcW hG cset rM W B c := by
  unfold JcW qinvW
  rw [KcW_agree cset cset' rM c c' hc1 hcs hV hRn hRn' hB, hc1, qc_agreeP hV h le_rfl hRn hRn' c.1]

end GridMaps
end CoreLean
