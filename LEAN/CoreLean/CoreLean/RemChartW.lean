module

public import CoreLean.RetainedFluctuationCoordinates
public import CoreLean.UnitMapsProof
public import CoreLean.JacF
public import CoreLean.RetainedStepFamily
public import CoreLean.RetainedUnitAverageLemma

@[expose] public section

/-! # The coordinates of the fluctuation at a configuration

The maps of `def:unit-average` in a setting of the coordinates (`CoordSetting`: `Q̃`, `q_c`, `(Lq_c)⁻¹`, `h`, `C`, `D̃`,
`B' = CB̃ − hD̃(CB̃)`) depend on the setting only through the reference configuration `V^{ref}` and the bonds `c'`, `b'`;
the transformations `u_c` and forms `A_c` enter only their bounds. `lem:remainder-local`(ii) needs them as functions of
the configuration of a quadruple (`V^{(n)} = Mⁿ(𝐔)`): here they are formed at any configuration `W` with given bonds
(`qinvW`, `hmapW`, `restrictStarW`, `CmapW`, `DsetW`, `BprimeW`, with `Bprime σ = BprimeW … σ.Vref`), and
`(X, B̃) ↦ B'_{e^{iX}V}(B̃)` is holomorphic where the hypotheses of `lem:unit-maps` hold at every bond of `c'`
(`BprimeW_analyticAt`: `Q̃` and `D̃` by `lem:unit-maps`(i), (iii), `(Lq_c)⁻¹` as the inverse of an invertible map which is
holomorphic in `X`).
* `qinvW`, `hmapW`, `restrictStarW`, `CmapW`, `DsetW`, `BprimeW`, `Bprime_eq_W`, `BprimeW_analyticAt`. -/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {h m k j : ℕ}

section Frame

variable (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))

/-- `(Lq_c)⁻¹` at a configuration `W`. -/
def qinvW (W : Config N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) : Mat →L[ℂ] Mat :=
  Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc W (cm h m k j c) c.1 h)

/-- `h` at a configuration `W`: `(hμ)(b₀(c)) = (Lq_c)⁻¹μ(c)` for `c ∈ c'`. -/
def hmapW (W : Config N (nn h m k j)) (D : Fin 4 × CoarseL h m k j → Mat) : Form1 N (nn h m k j) :=
  ∑ c ∈ cset, deltaB (cb h m k j c) (qinvW W c (D c))

/-- The bonds `b'^* = b' ∖ {b₀(c) | c ∈ c'}`. -/
def bStarW : Set (Fin 4 × FineL h m k j) := {b | b ∈ bset ∧ b ∉ cb h m k j '' (cset : Set (Fin 4 × CoarseL h m k j))}

open Classical in
/-- The restriction of a form to `b'^*`, extended by zero. -/
def restrictStarW (B : Form1 N (nn h m k j)) : Form1 N (nn h m k j) :=
  fun ν z => if (ν, z) ∈ bStarW cset bset then B ν z else 0

/-- `C` at a configuration `W`. -/
def CmapW (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j)) : Form1 N (nn h m k j) :=
  restrictStarW cset bset B -
    hmapW cset W fun c => ((2 * h + 1 : ℕ) : ℂ) • Qt W (cm h m k j c) c.1 h (restrictStarW cset bset B)

open Classical in
/-- `D̃` at a configuration `W`. -/
def DsetW (W : Config N (nn h m k j)) (a : ℝ) (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) : Mat :=
  if c ∈ cset then Dt W (cm h m k j c) c.1 h a B else 0

/-- `B' = CB̃ − hD̃(CB̃)` at a configuration `W`. -/
def BprimeW (rM : ℝ) (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j)) : Form1 N (nn h m k j) :=
  CmapW cset bset W B - hmapW cset W (DsetW cset W (a7 h rM) (CmapW cset bset W B))

/-- The restriction to `b'^*` as a continuous linear map. -/
def restrictStarL : Form1 N (nn h m k j) →L[ℂ] Form1 N (nn h m k j) :=
  LinearMap.toContinuousLinearMap
    { toFun := restrictStarW cset bset
      map_add' := fun B B' => by
        funext ν z
        simp only [restrictStarW, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a B => by
        funext ν z
        simp only [restrictStarW, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

lemma restrictStarL_apply (B : Form1 N (nn h m k j)) : restrictStarL cset bset B = restrictStarW cset bset B := rfl

end Frame

variable {G : GaugeGroup N} {rM : ℝ}

/-- **The maps of a setting are those at its reference configuration.** -/
theorem Bprime_eq_W (σ : CoordSetting G (r0 h rM) h m k j) : Bprime σ = BprimeW σ.cset σ.bset rM σ.Vref := rfl

/-- **`(X, B̃) ↦ B'_{e^{iX}V}(B̃)` is holomorphic** at `(X₀, B̃₀)` if at every bond `c ∈ c'` the conclusions of
`lem:unit-maps`(i), (iii) hold at `e^{iX₀}V` (`Lq_c` invertible, `Q̃` and `D̃` holomorphic in `(X, B)` on the balls of
the radii `c_um`, `a₇`), `‖B̃₀‖_c < c_um` on `b'^*` and `‖CB̃₀‖_c < a₇`. -/
theorem BprimeW_analyticAt (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (rM : ℝ) (V : Config N (nn h m k j)) (X₀ B₀ : Form1 N (nn h m k j)) {cum : ℝ} (hcum : 0 < cum)
    (hunit : ∀ c ∈ cset, IsUnit (((2 * h + 1 : ℕ) : ℂ) • qc (moveC V X₀) (cm h m k j c) c.1 h))
    (hQ : ∀ c ∈ cset, ∀ B : Form1 N (nn h m k j), normC (cm h m k j c) h c.1 B < cum →
      AnalyticAt ℂ (fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
        Qt (moveC V p.1) (cm h m k j c) c.1 h p.2) (X₀, B))
    (hD : ∀ c ∈ cset, ∀ B : Form1 N (nn h m k j), normC (cm h m k j c) h c.1 B < a7 h rM →
      AnalyticAt ℂ (fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
        Dt (moveC V p.1) (cm h m k j c) c.1 h (a7 h rM) p.2) (X₀, B))
    (hB₀ : ∀ c ∈ cset, normC (cm h m k j c) h c.1 (restrictStarW cset bset B₀) < cum)
    (hC₀ : ∀ c ∈ cset, normC (cm h m k j c) h c.1 (CmapW cset bset (moveC V X₀) B₀) < a7 h rM) :
    AnalyticAt ℂ (fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
      BprimeW cset bset rM (moveC V p.1) p.2) (X₀, B₀) := by
  -- `(Lq_c)⁻¹` is holomorphic in `X`
  have hqinv : ∀ c ∈ cset, AnalyticAt ℂ (fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
      qinvW (moveC V p.1) c) (X₀, B₀) := by
    intro c hc
    have hT : AnalyticAt ℂ (fun X => Qt (moveC V X) (cm h m k j c) c.1 h) X₀ :=
      JacF.analyticAt_clm_of_uncurry (hQ c hc 0 (by rw [normC_zero]; exact hcum))
    set Φ : (Form1 N (nn h m k j) →L[ℂ] Mat) →L[ℂ] (Mat →L[ℂ] Mat) :=
      ((2 * h + 1 : ℕ) : ℂ) • (ContinuousLinearMap.compL ℂ Mat (Form1 N (nn h m k j)) Mat).flip
        (deltaB (bZero (cm h m k j c) c.1 h))
    have hq : AnalyticAt ℂ (fun X => ((2 * h + 1 : ℕ) : ℂ) • qc (moveC V X) (cm h m k j c) c.1 h) X₀ :=
      AnalyticAt.comp_of_eq (g := fun T => Φ T) (f := fun X => Qt (moveC V X) (cm h m k j c) c.1 h)
        (Φ.analyticAt _) hT rfl
    have hinv := analyticAt_inverse (𝕜 := ℂ) (hunit c hc).unit
    rw [IsUnit.unit_spec] at hinv
    have h1 := AnalyticAt.comp_of_eq (g := Ring.inverse)
      (f := fun X => ((2 * h + 1 : ℕ) : ℂ) • qc (moveC V X) (cm h m k j c) c.1 h) hinv hq rfl
    exact AnalyticAt.comp_of_eq (g := fun X => qinvW (moveC V X) c)
      (f := fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) => p.1) h1 analyticAt_fst rfl
  -- `h` applied to a holomorphic `D`
  have hhm : ∀ D : Form1 N (nn h m k j) × Form1 N (nn h m k j) → (Fin 4 × CoarseL h m k j → Mat),
      (∀ c ∈ cset, AnalyticAt ℂ (fun p => D p c) (X₀, B₀)) →
      AnalyticAt ℂ (fun p => hmapW cset (moveC V p.1) (D p)) (X₀, B₀) := by
    intro D hDa
    unfold hmapW
    refine Finset.analyticAt_fun_sum _ fun c hc => ?_
    exact (deltaB (cb h m k j c)).analyticAt _ |>.comp ((hqinv c hc).clm_apply (hDa c hc))
  -- the restriction, `Q̃` and `C`
  have hR : AnalyticAt ℂ (fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
      restrictStarW cset bset p.2) (X₀, B₀) :=
    AnalyticAt.comp_of_eq (g := fun B => restrictStarL cset bset B) (f := Prod.snd)
      ((restrictStarL cset bset).analyticAt _) analyticAt_snd rfl
  have hC : AnalyticAt ℂ (fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
      CmapW cset bset (moveC V p.1) p.2) (X₀, B₀) := by
    unfold CmapW
    refine hR.sub (hhm _ fun c hc => ?_)
    have h1 := AnalyticAt.comp_of_eq (g := fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
      Qt (moveC V p.1) (cm h m k j c) c.1 h p.2)
      (f := fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) => (p.1, restrictStarW cset bset p.2))
      (hQ c hc _ (hB₀ c hc)) (analyticAt_fst.prod hR) rfl
    exact h1.const_smul (c := ((2 * h + 1 : ℕ) : ℂ))
  -- `D̃(CB̃)`
  have hDs : ∀ c ∈ cset, AnalyticAt ℂ (fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
      DsetW cset (moveC V p.1) (a7 h rM) (CmapW cset bset (moveC V p.1) p.2) c) (X₀, B₀) := by
    intro c hc
    simp only [DsetW, hc, ↓reduceIte]
    exact AnalyticAt.comp_of_eq (g := fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
      Dt (moveC V p.1) (cm h m k j c) c.1 h (a7 h rM) p.2)
      (f := fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) => (p.1, CmapW cset bset (moveC V p.1) p.2))
      (hD c hc _ (hC₀ c hc)) (analyticAt_fst.prod hC) rfl
  unfold BprimeW
  exact hC.sub (hhm _ hDs)


/-- **`lem:unit-maps` gives the holomorphy of `B'` at a configuration**: there is `c_um > 0` such that
`(X, B̃) ↦ B'_{e^{iX}V}(B̃)` is holomorphic at `(X₀, B̃₀)` if `V` is a gauge field, at every `c ∈ c'` the plaquettes of `V`
in `Δ'_c` are at most `α` and `X₀` is `𝔤^c`-valued and at most `ξ` there, `α + ξ ≤ c_um`, and `‖B̃₀‖_c < c_um` on
`b'^*`, `‖CB̃₀‖_c < a₇`. -/
theorem BprimeW_analyticAt_unitMaps [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (rM : ℝ)
    (hh : 28 ≤ 2 * h + 1) (hrM : 0 < rM) :
    ∃ cum > 0, ∀ {m k j : ℕ} [NeZero (nn h m k j)], 8 * h + 8 ≤ nn h m k j →
    ∀ (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
      (V : Config N (nn h m k j)) (X₀ B₀ : Form1 N (nn h m k j)), LatticeKappa.IsGField G V →
    (∀ c ∈ cset, ∃ α ξ : ℝ,
      (∀ μ' ν' z, z ∈ DeltaP (cm h m k j c) h → z + unit (nn h m k j) μ' ∈ DeltaP (cm h m k j c) h →
        z + unit (nn h m k j) ν' ∈ DeltaP (cm h m k j c) h →
        z + unit (nn h m k j) μ' + unit (nn h m k j) ν' ∈ DeltaP (cm h m k j c) h →
        hs (((plaq V μ' ν' z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ α) ∧
      (∀ ν z, z ∈ DeltaP (cm h m k j c) h → z + unit (nn h m k j) ν ∈ DeltaP (cm h m k j c) h →
        X₀ ν z ∈ G.lieC ∧ ‖X₀ ν z‖ ≤ ξ) ∧ 0 ≤ α ∧ 0 ≤ ξ ∧ α + ξ ≤ cum) →
    (∀ c ∈ cset, normC (cm h m k j c) h c.1 (restrictStarW cset bset B₀) < cum) →
    (∀ c ∈ cset, normC (cm h m k j c) h c.1 (CmapW cset bset (moveC V X₀) B₀) < a7 h rM) →
    AnalyticAt ℂ (fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
      BprimeW cset bset rM (moveC V p.1) p.2) (X₀, B₀) := by
  obtain ⟨cum, Cum, hcum, -, hU⟩ := unitMaps G hGc h rM hh hrM
  refine ⟨cum, hcum, fun {m k j} _ hn cset bset V X₀ B₀ hV hloc hB hC => ?_⟩
  refine BprimeW_analyticAt cset bset rM V X₀ B₀ hcum (fun c hc => ?_) (fun c hc B hB => ?_)
    (fun c hc B hB => ?_) hB hC
  · obtain ⟨α, ξ, hp, hX, hα, hξ, hαξ⟩ := hloc c hc
    exact (hU (nn h m k j) hn (cm h m k j c) c.1 V X₀ α ξ hV hp hX hα hξ hαξ).1.1
  · obtain ⟨α, ξ, hp, hX, hα, hξ, hαξ⟩ := hloc c hc
    exact ((hU (nn h m k j) hn (cm h m k j c) c.1 V X₀ α ξ hV hp hX hα hξ hαξ).2.1 B hB).2.2.1
  · obtain ⟨α, ξ, hp, hX, hα, hξ, hαξ⟩ := hloc c hc
    exact (hU (nn h m k j) hn (cm h m k j c) c.1 V X₀ α ξ hV hp hX hα hξ hαξ).2.2.2.2.2.2.2.1 B hB


/-- **`B'` at a configuration reads it on the bonds of the blocks `B¹(c)`, `c ∈ c'`** (`Qt_local`, `qc_local`, and
`Dt_congr` with `unitLog_local`). -/
theorem BprimeW_congr [NeZero (nn h m k j)] (hn : 4 * h + 2 ≤ nn h m k j)
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) (rM : ℝ)
    {W W' : Config N (nn h m k j)}
    (hWW : ∀ c ∈ cset, ∀ ν z, BondBc (cm h m k j c) h c.1 ν z → W ν z = W' ν z) (B : Form1 N (nn h m k j)) :
    BprimeW cset bset rM W B = BprimeW cset bset rM W' B := by
  -- `h` reads its argument at `c ∈ c'` only
  have hh : ∀ D D' : Fin 4 × CoarseL h m k j → Mat, (∀ c ∈ cset, D c = D' c) →
      hmapW cset W D = hmapW cset W' D' := fun D D' hD => by
    unfold hmapW
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [qinvW, qc_local hn (hWW c hc), hD c hc]
  have hC : CmapW cset bset W B = CmapW cset bset W' B := by
    unfold CmapW
    rw [hh _ (fun c => ((2 * h + 1 : ℕ) : ℂ) • Qt W' (cm h m k j c) c.1 h (restrictStarW cset bset B))
      fun c hc => by rw [Qt_local hn (hWW c hc)]]
  have hD : DsetW cset W (a7 h rM) (CmapW cset bset W' B) = DsetW cset W' (a7 h rM) (CmapW cset bset W' B) := by
    funext c
    unfold DsetW
    split_ifs with hc
    · exact Dt_congr (fun B' => unitLog_local hn (hWW c hc) B') _ _
    · rfl
  unfold BprimeW
  rw [hC, hD, hh _ _ fun _ _ => rfl]


/-- **`B'` along a holomorphic family of configurations**: `p ↦ B'_{W(p)}(B̃(p))` is holomorphic at `p₀` for a
holomorphic `B̃` if at every `c ∈ c'` the maps `Q̃`, `(Lq_c)⁻¹` and `D̃` at `W(p)` are holomorphic in `p` along
holomorphic arguments (`D̃` where `‖·‖_c < a₇` at `p₀`), and `‖CB̃(p₀)‖_c < a₇`. -/
theorem BprimeW_analyticAt_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) (rM : ℝ)
    (W : E → Config N (nn h m k j)) (Bf : E → Form1 N (nn h m k j)) (p₀ : E) (hBf : AnalyticAt ℂ Bf p₀)
    (hQ : ∀ c ∈ cset, ∀ B' : E → Form1 N (nn h m k j), AnalyticAt ℂ B' p₀ →
      AnalyticAt ℂ (fun p => Qt (W p) (cm h m k j c) c.1 h (B' p)) p₀)
    (hq : ∀ c ∈ cset, AnalyticAt ℂ (fun p => qinvW (W p) c) p₀)
    (hD : ∀ c ∈ cset, ∀ B' : E → Form1 N (nn h m k j), AnalyticAt ℂ B' p₀ →
      normC (cm h m k j c) h c.1 (B' p₀) < a7 h rM →
      AnalyticAt ℂ (fun p => Dt (W p) (cm h m k j c) c.1 h (a7 h rM) (B' p)) p₀)
    (hC₀ : ∀ c ∈ cset, normC (cm h m k j c) h c.1 (CmapW cset bset (W p₀) (Bf p₀)) < a7 h rM) :
    AnalyticAt ℂ (fun p => BprimeW cset bset rM (W p) (Bf p)) p₀ := by
  have hhm : ∀ D : E → (Fin 4 × CoarseL h m k j → Mat), (∀ c ∈ cset, AnalyticAt ℂ (fun p => D p c) p₀) →
      AnalyticAt ℂ (fun p => hmapW cset (W p) (D p)) p₀ := by
    intro D hDa
    unfold hmapW
    refine Finset.analyticAt_fun_sum _ fun c hc => ?_
    exact (deltaB (cb h m k j c)).analyticAt _ |>.comp ((hq c hc).clm_apply (hDa c hc))
  have hR : AnalyticAt ℂ (fun p => restrictStarW cset bset (Bf p)) p₀ :=
    AnalyticAt.comp_of_eq (g := fun B => restrictStarL cset bset B) (f := Bf)
      ((restrictStarL cset bset).analyticAt _) hBf rfl
  have hC : AnalyticAt ℂ (fun p => CmapW cset bset (W p) (Bf p)) p₀ := by
    unfold CmapW
    exact hR.sub (hhm _ fun c hc => (hQ c hc _ hR).const_smul (c := ((2 * h + 1 : ℕ) : ℂ)))
  have hDs : ∀ c ∈ cset, AnalyticAt ℂ (fun p =>
      DsetW cset (W p) (a7 h rM) (CmapW cset bset (W p) (Bf p)) c) p₀ := by
    intro c hc
    simp only [DsetW, hc, ↓reduceIte]
    exact hD c hc _ hC (hC₀ c hc)
  unfold BprimeW
  exact hC.sub (hhm _ hDs)


/-! ### The components of `B'` at a configuration -/

/-- `h` vanishes off the central bonds. -/
lemma hmapW_apply_not_central (cset : Finset (Fin 4 × CoarseL h m k j)) (W : Config N (nn h m k j))
    (D : Fin 4 × CoarseL h m k j → Mat) {ν : Fin 4} {z : FineL h m k j}
    (hz : (ν, z) ∉ cb h m k j '' (cset : Set (Fin 4 × CoarseL h m k j))) : hmapW cset W D ν z = 0 := by
  classical
  simp only [hmapW, Finset.sum_apply]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [deltaB_apply, if_neg]
  rintro ⟨h1, h2⟩
  exact hz ⟨c, hc, Prod.ext h1.symm h2.symm⟩

/-- `h` at the central bond of `c ∈ c'` is `(Lq_c)⁻¹D(c)`. -/
lemma hmapW_apply_central (hj : j < k) (cset : Finset (Fin 4 × CoarseL h m k j)) (W : Config N (nn h m k j))
    (D : Fin 4 × CoarseL h m k j → Mat) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) :
    hmapW cset W D (cb h m k j c).1 (cb h m k j c).2 = qinvW W c (D c) := by
  classical
  simp only [hmapW, Finset.sum_apply]
  rw [Finset.sum_eq_single c]
  · rw [deltaB_apply, if_pos ⟨rfl, rfl⟩]
  · intro c' _ hne
    rw [deltaB_apply, if_neg]
    rintro ⟨h1, h2⟩
    exact hne (cb_injective hj ((Prod.ext h1.symm h2.symm)))
  · intro hnc; exact absurd hc hnc

/-- **`B'` off the central bonds** is the restriction of `B̃` to `b'^*`. -/
lemma BprimeW_apply_not_central (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (rM : ℝ) (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j)) {ν : Fin 4} {z : FineL h m k j}
    (hz : (ν, z) ∉ cb h m k j '' (cset : Set (Fin 4 × CoarseL h m k j))) :
    BprimeW cset bset rM W B ν z = restrictStarW cset bset B ν z := by
  simp only [BprimeW, CmapW, Pi.sub_apply, hmapW_apply_not_central cset W _ hz, sub_zero]

/-- **`B'` at the central bond of `c ∈ c'`**: `−(Lq_c)⁻¹(LQ̃B̃(c) + D̃(CB̃)(c))`. -/
lemma BprimeW_apply_central (hj : j < k) (cset : Finset (Fin 4 × CoarseL h m k j))
    (bset : Finset (Fin 4 × FineL h m k j)) (rM : ℝ) (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j))
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) :
    BprimeW cset bset rM W B (cb h m k j c).1 (cb h m k j c).2 =
      restrictStarW cset bset B (cb h m k j c).1 (cb h m k j c).2 -
        qinvW W c (((2 * h + 1 : ℕ) : ℂ) • Qt W (cm h m k j c) c.1 h (restrictStarW cset bset B)) -
        qinvW W c (Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B)) := by
  classical
  simp only [BprimeW, CmapW, Pi.sub_apply, hmapW_apply_central hj cset W _ hc, DsetW, if_pos hc]

end RetainedUnit
end CoreLean
