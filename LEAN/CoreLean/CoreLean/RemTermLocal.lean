module

public import CoreLean.RemBoxLocal
public import CoreLean.RemJacQuad
public import CoreLean.RemDtBound

@[expose] public section

/-! # The locality of the gauge-fixing and Jacobian terms at a quadruple

`lem:remainder-local`(ii), "they depend on these on `Y` only": at a cube `□` whose `□̃¹` contains the box of the point
of the term (F599: `□̃⁹` lies in the union), the terms agree at `(U₁, A₁)` and `(U₂, A₂)` if `U₁ = U₂` on `□̃⁹` and
`A₁ = A₂` at the bonds whose two blocks lie in `□̃⁹`:
* `G_y`: it reads `V^{(n)} = Mⁿ(U)` and `B'` on the bonds of `B(y)` (`gaugeTerm_local`, `Vq_local_blocks`,
  `Bprime_box_local`; `gaugeYW_local`);
* `J_c = log det(I − (Lq_c)⁻¹K_c(CB̃))`: `(Lq_c)⁻¹` and `K_c` read `V^{(n)}` on `B¹(c)` (`qc_local`, `Dt_local`) and
  `K_c` reads `CB̃` on `B¹(c)` (`KcW_restrict`), which reads `V^{(n)}` and `B̃` on the boxes of the neighbours
  (`CmapW_congr_at`; `jacC_local`);
* `J_b = log detC(B'(b))` (`Bprime_box_local`; `jacB_local`).
* `KcW_congr_W`, `gaugeYW_local`, `jacC_local`, `jacB_local`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedUnit

open MultiscaleAverages LatticePaths AxialReference RelativeAverage

variable {N : ℕ} {h m k j : ℕ} {G : GaugeGroup N}

/-- **`K_c` reads the configuration on `B¹(c)` only.** -/
lemma KcW_congr_W [NeZero (nn h m k j)] (hn : 4 * h + 2 ≤ nn h m k j) (cset : Finset (Fin 4 × CoarseL h m k j))
    (rM : ℝ) {W W' : Config N (nn h m k j)} (B : Form1 N (nn h m k j)) {c : Fin 4 × CoarseL h m k j}
    (hW : ∀ ν z, BondBc (cm h m k j c) h c.1 ν z → W ν z = W' ν z) :
    KcW cset rM W B c = KcW cset rM W' B c := by
  classical
  unfold KcW DsetW
  by_cases hc : c ∈ cset
  · simp only [hc, ↓reduceIte, Dt_local hn hW]
  · simp only [hc, ↓reduceIte]

end RetainedUnit

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {n : ℕ}
variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC

/-- **`G_y` is local** on `□̃⁹`, for a cube whose `□̃¹` contains the box of `y`. -/
theorem gaugeYW_local (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ)
    {q : Cube T hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) (hqn : (q.1 : ℕ) = n) (y : Site (nn (hS S) S.mT S.k (n + 1)))
    (hbox : (⋃ z ∈ DeltaP (up (hS S) S.mT S.k n y) (hS S), blockN S n z) ⊆ enl (S := T) q 1)
    {U₁ U₂ : Config N (SequenceAverages.N0 T)}
    (hU : ∀ κ x, x ∈ enl (S := T) q 9 → x + unit _ κ ∈ enl (S := T) q 9 → U₁ κ x = U₂ κ x)
    {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)}
    (hA : ∀ μ z, blockN S n z ⊆ enl (S := T) q 9 → blockN S n (z + unit _ μ) ⊆ enl (S := T) q 9 → A₁ μ z = A₂ μ z) :
    gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k U₁ n) g y A₁ =
      gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k U₂ n) g y A₂ := by
  classical
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := le_trans (by omega) (hlev n)
  have hbl : ∀ z, Bm (up (hS S) S.mT S.k n y) (hS S) z → blockN S n z ⊆ enl (S := T) q 9 := fun z hz x hx =>
    CoreLean.WalkFamilies.enl_mono q (by norm_num) (hbox (Set.mem_biUnion (inBc_deltaP (μ := 0) (Or.inl hz)) hx))
  unfold gaugeYW
  split_ifs
  · refine gaugeTerm_local hroom (fun μ z h1 h2 => Vq_local_blocks (T) hn.le hlev hU (hbl z h1) (hbl _ h2))
      (fun μ z h1 _ => ?_)
    exact Bprime_box_local mw hmw hC hn hlev hD h3L hR8 cset bset hcO rM hq hqn _ hbox hU
      (fun μ' z' hz' hz'' => by simp only [Pi.smul_apply, hA μ' z' hz' hz'']) μ z (inBc_deltaP (μ := 0) (Or.inl h1))
  · rfl

/-- **`J_b` is local** on `□̃⁹`, for a cube whose `□̃¹` contains a box containing the first end of `b`. -/
theorem jacB_local (hG : G.LieInput) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ)
    {q : Cube T hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) (hqn : (q.1 : ℕ) = n) (yl : Site (nn (hS S) S.mT S.k n))
    (hbox : (⋃ z ∈ DeltaP yl (hS S), blockN S n z) ⊆ enl (S := T) q 1)
    {U₁ U₂ : Config N (SequenceAverages.N0 T)}
    (hU : ∀ κ x, x ∈ enl (S := T) q 9 → x + unit _ κ ∈ enl (S := T) q 9 → U₁ κ x = U₂ κ x)
    {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)}
    (hA : ∀ μ z, blockN S n z ⊆ enl (S := T) q 9 → blockN S n (z + unit _ μ) ⊆ enl (S := T) q 9 → A₁ μ z = A₂ μ z)
    (b : Fin 4 × FineL (hS S) S.mT S.k n) (hb : b.2 ∈ DeltaP yl (hS S)) :
    jacRW hG cset bset rM (Vq (hS S) S.mT S.k U₁ n) g (Sum.inr b) A₁ =
      jacRW hG cset bset rM (Vq (hS S) S.mT S.k U₂ n) g (Sum.inr b) A₂ := by
  show Complex.log (detC hG (BprimeW cset bset rM (Vq (hS S) S.mT S.k U₁ n) ((g : ℂ) • A₁) b.1 b.2)) =
    Complex.log (detC hG (BprimeW cset bset rM (Vq (hS S) S.mT S.k U₂ n) ((g : ℂ) • A₂) b.1 b.2))
  rw [Bprime_box_local mw hmw hC hn hlev hD h3L hR8 cset bset hcO rM hq hqn yl hbox hU
    (B₁ := (g : ℂ) • A₁) (B₂ := (g : ℂ) • A₂)
    (fun μ' z' hz' hz'' => by simp only [Pi.smul_apply, hA μ' z' hz' hz'']) b.1 b.2 hb]

/-- **`J_c` is local** on `□̃⁹`, for a cube whose `□̃¹` contains the box of `c`. -/
theorem jacC_local (hG : G.LieInput) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ)
    {q : Cube T hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    {c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n} (hc₀ : c₀ ∈ cset)
    (hbox : (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S), blockN S n z) ⊆ enl (S := T) q 1)
    {U₁ U₂ : Config N (SequenceAverages.N0 T)}
    (hU : ∀ κ x, x ∈ enl (S := T) q 9 → x + unit _ κ ∈ enl (S := T) q 9 → U₁ κ x = U₂ κ x)
    {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)}
    (hA : ∀ μ z, blockN S n z ⊆ enl (S := T) q 9 → blockN S n (z + unit _ μ) ⊆ enl (S := T) q 9 → A₁ μ z = A₂ μ z) :
    jacRW hG cset bset rM (Vq (hS S) S.mT S.k U₁ n) g (Sum.inl c₀) A₁ =
      jacRW hG cset bset rM (Vq (hS S) S.mT S.k U₂ n) g (Sum.inl c₀) A₂ := by
  classical
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := le_trans (by omega) (hlev n)
  set W₁ := Vq (hS S) S.mT S.k U₁ n
  set W₂ := Vq (hS S) S.mT S.k U₂ n
  -- the boxes of the bonds of `c'` near `c₀` lie in `□̃⁹`
  have hx1 : LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c₀, hcO c₀ hc₀⟩) ∈ enl (S := T) q 1 :=
    hbox (lbc_mem_boxR hn hlev ⟨c₀, hcO c₀ hc₀⟩)
  have hboxN : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆ enl (S := T) q 9 := by
    intro c' hc' hr
    rcases hr with e | hb
    · subst e; exact hbox.trans (CoreLean.WalkFamilies.enl_mono q (by norm_num))
    · have hx' : LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hcO c' hc'⟩) ∈ enl (S := T) q 1 :=
        hbox (bond_mem_boxR hn hb (central_mem_bO S hn c' (hcO c' hc')))
      exact (box_of_lbc_enl mw hmw hC hn hlev hD h3L (r := 1) (by omega) hq ⟨c', hcO c' hc'⟩ hx').trans
        (CoreLean.WalkFamilies.enl_mono q (by norm_num))
  have hWc : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∀ ν z, BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z → W₁ ν z = W₂ ν z :=
    fun c' hc' hr ν z hz => Vq_local_blocks (T) hn.le hlev hU
      (fun x hx => hboxN c' hc' hr (Set.mem_biUnion (inBc_deltaP hz.1) hx))
      (fun x hx => hboxN c' hc' hr (Set.mem_biUnion (inBc_deltaP hz.2) hx))
  have hAc : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∀ ν z, BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z →
        restrictStarW cset bset ((g : ℂ) • A₁) ν z = restrictStarW cset bset ((g : ℂ) • A₂) ν z := by
    intro c' hc' hr ν z hz
    unfold restrictStarW
    simp only [Pi.smul_apply, hA ν z (fun x hx => hboxN c' hc' hr (Set.mem_biUnion (inBc_deltaP hz.1) hx))
      (fun x hx => hboxN c' hc' hr (Set.mem_biUnion (inBc_deltaP hz.2) hx))]
  -- `CB̃` on `B¹(c₀)`
  have hCr : restrictC (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1 (CmapW cset bset W₁ ((g : ℂ) • A₁)) =
      restrictC (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1 (CmapW cset bset W₂ ((g : ℂ) • A₂)) := by
    refine restrictC_eq_of_agree fun ν z hbz =>
      CmapW_congr_at hroom hn cset bset (hAc c₀ hc₀ (Or.inl rfl) ν z hbz) fun c' hc' he => ?_
    have hb' : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1 (cb (hS S) S.mT S.k n c').1
        (cb (hS S) S.mT S.k n c').2 := by rw [he]; exact hbz
    exact ⟨hWc c' hc' (Or.inr hb'), restrictC_eq_of_agree (hAc c' hc' (Or.inr hb'))⟩
  show JcW hG cset rM W₁ (CmapW cset bset W₁ ((g : ℂ) • A₁)) c₀ = JcW hG cset rM W₂ (CmapW cset bset W₂ ((g : ℂ) • A₂)) c₀
  have hq' : qinvW W₁ c₀ = qinvW W₂ c₀ := by
    simp only [qinvW, qc_local hroom (hWc c₀ hc₀ (Or.inl rfl))]
  have hK : KcW cset rM W₁ (CmapW cset bset W₁ ((g : ℂ) • A₁)) c₀ =
      KcW cset rM W₂ (CmapW cset bset W₂ ((g : ℂ) • A₂)) c₀ := by
    rw [KcW_restrict hroom cset rM W₁ _ hc₀, hCr, ← KcW_restrict hroom cset rM W₁ _ hc₀,
      KcW_congr_W hroom cset rM _ (hWc c₀ hc₀ (Or.inl rfl))]
  unfold JcW
  rw [hq', hK]

end WalkFamilies
end CoreLean
