module

public import CoreLean.RemChartW
public import CoreLean.RemDtGauge

@[expose] public section

/-! # The covariance of the coordinates of the fluctuation at a configuration

`lem:unit-maps`(iv) for the maps of `RemChartW` at a configuration `W` with bonds `c'`, `b'`, under a complex gauge
transformation `w` of `T^{(j)}`, exactly: `b'^*` is a set of bonds, so the restriction commutes with `B ↦ B^w`
(`restrictStarW_gauge`); `h` is covariant (`hmapW_gauge`, from `qinv_gauge`), `C` is covariant (`CmapW_gauge`, from
`Qt_gauge`), and where `D̃` is covariant at the bonds of `c'` (`Dt_gauge`) so is `B' = CB̃ − hD̃(CB̃)`
(`BprimeW_gauge`).
* `restrictStarW_gauge`, `hmapW_gauge`, `CmapW_gauge`, `BprimeW_gauge`, `BprimeW_gauge_at`. -/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {h m k j : ℕ}

/-- **The restriction to `b'^*` commutes with `B ↦ B^w`.** -/
lemma restrictStarW_gauge (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (w : Site (nn h m k j) → GLN) (B : Form1 N (nn h m k j)) :
    restrictStarW cset bset (AdF w B) = AdF w (restrictStarW cset bset B) := by
  funext ν z
  simp only [restrictStarW, AdF]
  split_ifs
  · rfl
  · simp [Ad]

/-- **`h` at `W` is covariant**: `h_{W^w}(Ad_{w(c₋)}D) = (h_W D)^w`. -/
lemma hmapW_gauge (cset : Finset (Fin 4 × CoarseL h m k j)) (hn : 4 * h + 2 ≤ nn h m k j)
    (W : Config N (nn h m k j)) (w : Site (nn h m k j) → GLN) (D : Fin 4 × CoarseL h m k j → Mat) :
    hmapW cset (W.gauge w) (fun c => Ad (w (cm h m k j c)) (D c)) = AdF w (hmapW cset W D) := by
  simp only [hmapW, qinvW, AdF_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [qinv_gauge hn W w (cm h m k j c) c.1 (D c), AdF_deltaB]

/-- **`C` at `W` is covariant**: `C_{W^w}(B^w) = (C_W B)^w`. -/
lemma CmapW_gauge (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (hn : 4 * h + 2 ≤ nn h m k j) (W : Config N (nn h m k j)) (w : Site (nn h m k j) → GLN)
    (B : Form1 N (nn h m k j)) : CmapW cset bset (W.gauge w) (AdF w B) = AdF w (CmapW cset bset W B) := by
  simp only [CmapW]
  rw [restrictStarW_gauge]
  have e : (fun c : Fin 4 × CoarseL h m k j => ((2 * h + 1 : ℕ) : ℂ) •
      Qt (W.gauge w) (cm h m k j c) c.1 h (AdF w (restrictStarW cset bset B))) =
      fun c => Ad (w (cm h m k j c)) (((2 * h + 1 : ℕ) : ℂ) •
        Qt W (cm h m k j c) c.1 h (restrictStarW cset bset B)) := by
    funext c
    rw [Qt_gauge hn, Ad_smul]
  rw [e, hmapW_gauge cset hn, AdF_sub]

/-- **`B'` at `W` is covariant** where `D̃` is covariant at the bonds of `c'`:
`B'_{W^w}(B^w) = (B'_W(B))^w`. -/
lemma BprimeW_gauge (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (hn : 4 * h + 2 ≤ nn h m k j) (rM : ℝ) (W : Config N (nn h m k j)) (w : Site (nn h m k j) → GLN)
    (B : Form1 N (nn h m k j))
    (hD : ∀ c ∈ cset, Dt (W.gauge w) (cm h m k j c) c.1 h (a7 h rM) (AdF w (CmapW cset bset W B)) =
      Ad (w (cm h m k j c)) (Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B))) :
    BprimeW cset bset rM (W.gauge w) (AdF w B) = AdF w (BprimeW cset bset rM W B) := by
  simp only [BprimeW]
  rw [CmapW_gauge cset bset hn]
  have e : DsetW cset (W.gauge w) (a7 h rM) (AdF w (CmapW cset bset W B)) =
      fun c => Ad (w (cm h m k j c)) (DsetW cset W (a7 h rM) (CmapW cset bset W B) c) := by
    funext c
    simp only [DsetW]
    split_ifs with hc
    · exact hD c hc
    · simp [Ad]
  rw [e, hmapW_gauge cset hn, AdF_sub]

/-- **`B'` at `W` is covariant at a bond `b`** where `D̃` is covariant at the bonds `c ∈ c'` with `b₀(c) = b`:
`B'_{W^w}(B^w)(b) = Ad_{w(b₋)}B'_W(B)(b)`; `C` and `h` are covariant exactly, and `h` puts the value of `c` at `b₀(c)`. -/
lemma BprimeW_gauge_at (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (hn : 4 * h + 2 ≤ nn h m k j) (rM : ℝ) (W : Config N (nn h m k j)) (w : Site (nn h m k j) → GLN)
    (B : Form1 N (nn h m k j)) (b : Fin 4 × Site (nn h m k j))
    (hD : ∀ c ∈ cset, cb h m k j c = b →
      Dt (W.gauge w) (cm h m k j c) c.1 h (a7 h rM) (AdF w (CmapW cset bset W B)) =
        Ad (w (cm h m k j c)) (Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B))) :
    BprimeW cset bset rM (W.gauge w) (AdF w B) b.1 b.2 = Ad (w b.2) (BprimeW cset bset rM W B b.1 b.2) := by
  classical
  set C := CmapW cset bset W B with hCd
  -- the corrected values of `D̃` agree with `Ad D̃` at the bonds of `c'` read at `b`
  set D' : Fin 4 × CoarseL h m k j → Mat := fun c => Ad (w (cm h m k j c)) (DsetW cset W (a7 h rM) C c) with hD'd
  have hh : hmapW cset (W.gauge w) (DsetW cset (W.gauge w) (a7 h rM) (AdF w C)) b.1 b.2 =
      hmapW cset (W.gauge w) D' b.1 b.2 := by
    simp only [hmapW, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [deltaB_apply, deltaB_apply]
    split_ifs with hb
    · have hcb : cb h m k j c = b := Prod.ext hb.1.symm hb.2.symm
      simp only [hD'd, DsetW, if_pos hc]
      rw [hD c hc hcb]
    · rfl
  have e1 : BprimeW cset bset rM (W.gauge w) (AdF w B) b.1 b.2 =
      AdF w C b.1 b.2 - hmapW cset (W.gauge w) (DsetW cset (W.gauge w) (a7 h rM) (AdF w C)) b.1 b.2 := by
    simp only [BprimeW, Pi.sub_apply]
    rw [CmapW_gauge cset bset hn]
  rw [e1, hh, hmapW_gauge cset hn]
  simp only [BprimeW, Pi.sub_apply, AdF, Ad_sub]
  rfl

end RetainedUnit
end CoreLean
