module

public import CoreLean.RemBprimeLocal
public import CoreLean.RetainedUnitAverageComplex

@[expose] public section

/-! # The values of `CB̃` and `B'` in `𝔤^c`, locally

`lem:remainder-local`(ii), invariance: the data `𝔟`, the gauge-fixing and the Jacobian terms are read from `B'` with
values in `𝔤^c` for `B̃ = gCA` with `A` with values in `𝔤^c`. At a configuration `W` and a form `B̃` with values in
`𝔤^c`:
* `B̃|_{b'^*}` has values in `𝔤^c` (`restrictStarW_mem`);
* off the central bonds `CB̃ = B'` is `B̃|_{b'^*}`; at the central bond of `c' ∈ c'`,
  `CB̃(b₀(c')) = B̃|_{b'^*}(b₀(c')) − (Lq_{c'})⁻¹LQ̃(B̃)(c')`, in `𝔤^c` where `W` satisfies the hypothesis of
  `lem:unit-average-bond` at `c'` (`LQt_mem_lieC`, `inv_mem_lieC`; `CmapW_mem_at`);
* `B'(b₀(c)) = CB̃(b₀(c)) − (Lq_c)⁻¹D̃(CB̃)(c)`, and `D̃(CB̃)(c)` reads `CB̃` on `B¹(c)` only (`Dt_restrict'`), so `B'(b₀(c))`
  is in `𝔤^c` where the hypothesis holds at `c` and at the bonds `c'` whose central bonds lie in `B¹(c)` and
  `‖CB̃‖_c ≤ a₇` (`Dt_mem_lieC`; `BprimeW_mem_central`, `BprimeW_mem_not_central`).
* `restrictStarW_mem`, `CmapW_mem_at`, `BprimeW_mem_central`, `BprimeW_mem_not_central`. -/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} (hG : G.LieInput) {rM : ℝ} {h m k j : ℕ} [NeZero (nn h m k j)]

omit [NeZero N] [NeZero (nn h m k j)] in
include hG in
/-- `B̃|_{b'^*}` has values in `𝔤^c`. -/
lemma restrictStarW_mem (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    {B : Form1 N (nn h m k j)} (hB : ∀ ν z, B ν z ∈ G.lieC) (ν : Fin 4) (z : FineL h m k j) :
    restrictStarW cset bset B ν z ∈ G.lieC := by
  unfold restrictStarW
  split_ifs
  · exact hB ν z
  · exact (G.lieCSubmodule hG).zero_mem

include hG in
/-- **`CB̃` at a bond is in `𝔤^c`** where `W` satisfies the hypothesis of `lem:unit-average-bond` at the bond `c' ∈ c'`
whose central bond it is. -/
theorem CmapW_mem_at (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) (hrM : 0 < rM) (hj : j < k) (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (W : Config N (nn h m k j)) {B : Form1 N (nn h m k j)} (hB : ∀ ν z, B ν z ∈ G.lieC) (ν : Fin 4)
    (z : FineL h m k j)
    (hH : ∀ c' ∈ cset, cb h m k j c' = (ν, z) →
      ∃ (u : Site (nn h m k j) → GLN) (A' : Form1 N (nn h m k j)), BondHyp G h rM (cm h m k j c') c'.1 W u A') :
    CmapW cset bset W B ν z ∈ G.lieC := by
  have hS := restrictStarW_mem hG cset bset hB
  by_cases hz : (ν, z) ∈ cb h m k j '' (cset : Set (Fin 4 × CoarseL h m k j))
  · obtain ⟨c', hc', he⟩ := hz
    obtain ⟨u, A', H⟩ := hH c' hc' he
    have e1 : ν = (cb h m k j c').1 := by rw [he]
    have e2 : z = (cb h m k j c').2 := by rw [he]
    subst e1 e2
    simp only [CmapW, Pi.sub_apply, hmapW_apply_central hj cset _ _ hc', qinvW]
    exact (G.lieCSubmodule hG).sub_mem (hS _ _) (inv_mem_lieC H hG hGc hr hLog hrM
      (LQt_mem_lieC H hG hGc hr hLog hrM (fun ν z => hS ν z)))
  · simp only [CmapW, Pi.sub_apply, hmapW_apply_not_central cset _ _ hz, sub_zero]
    exact hS ν z

include hG in
/-- **`B'` at the central bond of `c ∈ c'` is in `𝔤^c`** where the hypothesis of `lem:unit-average-bond` holds at `c`
and at the bonds `c' ∈ c'` whose central bonds lie in `B¹(c)`, and `‖CB̃‖_c ≤ a₇`. -/
theorem BprimeW_mem_central (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) (hrM : 0 < rM) (hj : j < k) (hn : 4 * h + 2 ≤ nn h m k j) (cset : Finset (Fin 4 × CoarseL h m k j))
    (bset : Finset (Fin 4 × FineL h m k j)) (W : Config N (nn h m k j)) {B : Form1 N (nn h m k j)}
    (hB : ∀ ν z, B ν z ∈ G.lieC) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset)
    {u : Site (nn h m k j) → GLN} {A' : Form1 N (nn h m k j)} (Hc : BondHyp G h rM (cm h m k j c) c.1 W u A')
    (hH : ∀ c' ∈ cset, BondBc (cm h m k j c) h c.1 (cb h m k j c').1 (cb h m k j c').2 →
      ∃ (u : Site (nn h m k j) → GLN) (A' : Form1 N (nn h m k j)), BondHyp G h rM (cm h m k j c') c'.1 W u A')
    (hBs : normC (cm h m k j c) h c.1 (CmapW cset bset W B) ≤ a7 h rM) :
    BprimeW cset bset rM W B (cb h m k j c).1 (cb h m k j c).2 ∈ G.lieC := by
  have hS := restrictStarW_mem hG cset bset hB
  rw [BprimeW_apply_central hj cset bset rM W B hc]
  -- `D̃(CB̃)(c)` reads `CB̃` on `B¹(c)`, where it is in `𝔤^c`
  have hCB : ∀ ν z, BondBc (cm h m k j c) h c.1 ν z → CmapW cset bset W B ν z ∈ G.lieC := fun ν z hb =>
    CmapW_mem_at hG hGc hr hLog hrM hj cset bset W hB ν z fun c' hc' he => hH c' hc' (by rw [he]; exact hb)
  have hD : Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B) =
      Dt W (cm h m k j c) c.1 h (a7 h rM) (restrictC (cm h m k j c) h c.1 (CmapW cset bset W B)) :=
    Dt_restrict' hn W _ _ _ (by rw [restrictC_restrictC])
  have hDm : Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B) ∈ G.lieC := by
    rw [hD]
    exact Dt_mem_lieC Hc hG hGc hr hLog hrM (restrictC_mem_lieC hG hCB) (by rw [normC_restrictC]; exact hBs)
  simp only [qinvW]
  exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (hS _ _)
    (inv_mem_lieC Hc hG hGc hr hLog hrM (LQt_mem_lieC Hc hG hGc hr hLog hrM (fun ν z => hS ν z))))
    (inv_mem_lieC Hc hG hGc hr hLog hrM hDm)

omit [NeZero N] [NeZero (nn h m k j)] in
include hG in
/-- **`B'` off the central bonds is in `𝔤^c`.** -/
theorem BprimeW_mem_not_central (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (W : Config N (nn h m k j)) {B : Form1 N (nn h m k j)} (hB : ∀ ν z, B ν z ∈ G.lieC) {ν : Fin 4}
    {z : FineL h m k j} (hz : (ν, z) ∉ cb h m k j '' (cset : Set (Fin 4 × CoarseL h m k j))) :
    BprimeW cset bset rM W B ν z ∈ G.lieC := by
  rw [BprimeW_apply_not_central cset bset rM W B hz]
  exact restrictStarW_mem hG cset bset hB ν z

end RetainedUnit
end CoreLean
