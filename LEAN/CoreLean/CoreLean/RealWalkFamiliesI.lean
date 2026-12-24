module

public import CoreLean.ConjAlgebra
public import CoreLean.USE0
public import CoreLean.LB1
public import CoreLean.WalkLemmaStatements

@[expose] public section

/-!
# `lem:real-walk-families`(i): the conjugate of a quadruple and the conjugation invariance of the local domains

BALABAN_CORE.tex, l. 9762 (i). For a quadruple `q = (𝐔, K, ψ, p)`, `q̄ = (Ū, K^*, ψ^*, p^*)`:

* `conj_move`: `\overline{(e^{ia₀A''}U, K, ψ, p)} = (e^{ia₀A''^*}Ū, K^*, ψ^*, p^*)`, and `Ū = U` for a gauge field;
* `smallCfg_conj`, `QSmall_conj`: a configuration small on `Q` with `(α, α₁)` has a conjugate small on `Q` with the
  same numbers: the representation `e^{ia₀A''^*}Ū₀` with the same `v` and `A` (`v` unitary, so `v̄ = v`, and
  `\overline{e^{iA}} = e^{iA}` for Hermitian `A`), `‖Z^*‖ = ‖Z‖`, `Ad_{Ū₀}Z^* = (Ad_{U₀}Z)^*`;
* `vxSize_conj`: the size of the second entry in `𝔔^γ_v` is the same for `q̄` (the transports of `Ū` are the
  conjugates of those of `U`, `hol_conjC`);
* `conjInvariant_*`: the families `𝔔_w`, `𝔔_u`, `𝔔^γ_v`, `𝔔_Y`, `𝔔_X`, `𝔔_Γ`, `𝔔'_Γ`, `𝔔_{ΓX}` (the torus versions `QvT`,
  `QXT`, `QGamXT`, which the walk lemmata use) are conjugation invariant; `Admissible.conj`;
* `Quad.conj_conj`, `Quad.conj_gauge` (`\overline{q^u} = q̄^{ū}`), `Quad.EqOn.conj`, and `conjGauge` in `G^c`.
-/

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ConjAlgebra

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

lemma conjCfg_eq (U : Config N (SequenceAverages.N0 S)) : conjCfg U = conjC U := rfl

lemma conjGauge_eq (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) : conjGauge u = fun x => conjU (u x) := rfl

lemma conjGauge_conjGauge (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) : conjGauge (conjGauge u) = u :=
  funext fun x => conjU_conjU (u x)

lemma conjGauge_mem {G : GaugeGroup N} {u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.complexified) :
    ∀ x, conjGauge u x ∈ G.complexified := fun x => conjU_mem_complexified (hu x)

/-- The entries of a quadruple with their adjoints. -/
def starQ (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
    Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S) :=
  (fun μ x => (v.1 μ x)ᴴ, fun μ ν x => (v.2.1 μ ν x)ᴴ, fun x => (v.2.2.1 x)ᴴ, fun μ x => (v.2.2.2 μ x)ᴴ)

/-- `q̄` of a moved quadruple: `\overline{(e^{ia₀A''}U, K, ψ, p)} = (e^{ia₀A''^*}Ū, K^*, ψ^*, p^*)`. -/
lemma conj_move (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
    (Quad.move U v).conj = Quad.move (conjCfg U) (starQ v) := by
  simp only [Quad.conj, Quad.move, starQ, conjCfg_eq, conjC_moveC]
  congr 2
  funext μ x
  simp [Matrix.conjTranspose_smul]

/-- For a gauge field `U` (values in `G`), `Ū = U`. -/
lemma conjCfg_of_gauge {G : GaugeGroup N} {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) :
    conjCfg U = U :=
  funext fun μ => funext fun x => conjU_of_unitary (G.unitary _ (hU μ x))

lemma Quad.conj_conj (Φ : Quad S N) : Φ.conj.conj = Φ := by
  cases Φ
  simp only [Quad.conj, Matrix.conjTranspose_conjTranspose, conjCfg_eq, conjC_conjC]

/-- `\overline{q^u} = q̄^{ū}`. -/
lemma Quad.conj_gauge (Φ : Quad S N) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (Φ.gauge u).conj = Φ.conj.gauge (conjGauge u) := by
  simp only [Quad.conj, Quad.gauge, conjCfg_eq, conjC_gauge, conjGauge_eq, Ad_conjU]
  congr 1
  funext μ x
  exact (Ad_conjU (u x) (Φ.p μ x)).symm

lemma Quad.EqOn.conj {Φ Φ' : Quad S N} {X : Set Fine} (h : Φ.EqOn Φ' X) : Φ.conj.EqOn Φ'.conj X := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x hx => by simp only [Quad.conj, h1 x hx], fun μ x hx hx' => ?_,
    fun μ ν x a b c d => by simp only [Quad.conj, h3 μ ν x a b c d]⟩
  obtain ⟨hU, hp⟩ := h2 μ x hx hx'
  exact ⟨by simp only [Quad.conj, conjCfg, hU], by simp only [Quad.conj, hp]⟩

/-! ### Smallness -/

variable (G : GaugeGroup N)

/-- **A configuration small on `Q` has a conjugate small on `Q`** with the same numbers. -/
lemma smallCfg_conj {j : ℕ} {Q : Set Fine} {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (h : smallCfg G j Q U α α₁) : smallCfg G j Q (conjCfg U) α α₁ := by
  obtain ⟨U0, B, hUB, A, v, hv, hA, hB, hgauge, hbd, hdiff⟩ := h
  refine ⟨conjCfg U0, fun μ x => (B μ x)ᴴ, fun μ x hx hx' => ?_, A, v, hv, hA,
    fun μ x => CoreLean.GaugeGroup.conjTranspose_mem_lieC (hB μ x), fun μ x hx hx' => ?_, fun μ x hx hx' => ?_,
    fun μ μ' ν x h1 h2 h3 h4 h5 => ?_⟩
  · show conjU (U μ x) = _
    rw [hUB μ x hx hx']
    exact congrFun (congrFun (conjC_moveC U0 B) μ) x
  · -- `Ū₀^v = \overline{U₀^v} = \overline{e^{iA}} = e^{iA}`, `v` unitary and `A` Hermitian
    have hvv : (fun y => conjU (v y)) = v := funext fun y => conjU_of_unitary (G.unitary _ (hv y))
    have e1 : (conjCfg U0).gauge v = conjC (U0.gauge v) := by
      rw [conjCfg_eq, conjC_gauge, hvv]
    rw [e1]
    show conjU ((U0.gauge v) μ x) = _
    rw [hgauge μ x hx hx', conjU_expU, (hA μ x).1]
  · obtain ⟨b1, b2⟩ := hbd μ x hx hx'
    exact ⟨b1, by rw [Matrix.l2_opNorm_conjTranspose]; exact b2⟩
  · obtain ⟨b1, b2⟩ := hdiff μ μ' ν x h1 h2 h3 h4 h5
    refine ⟨b1, ?_⟩
    have e : Ad (conjCfg U0 μ' x) (B ν (x + unit _ μ'))ᴴ - (B ν x)ᴴ =
        (Ad (U0 μ' x) (B ν (x + unit _ μ')) - B ν x)ᴴ := by
      rw [Matrix.conjTranspose_sub, ← Ad_conjU]; rfl
    rw [e, Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    exact b2

lemma QSmall_conj {c : ℝ} {m : ℕ} {q : Cube S hM hR} {Φ : Quad S N} (h : Φ ∈ QSmall G c m q) :
    Φ.conj ∈ QSmall G c m q := by
  obtain ⟨α, α₁, h0, h1, h2, hs⟩ := h
  exact ⟨α, α₁, h0, h1, h2, smallCfg_conj G hs⟩

/-! ### The size of the second entry -/

lemma supIn_conj {ι : Type*} (f : ι → Fine → Mat) (P : ι → Fine → Prop) :
    supIn (fun i x => (f i x)ᴴ) P = supIn f P := by
  have e : (fun a : ι × Fine => ‖(f a.1 a.2)ᴴ‖) = fun a => ‖f a.1 a.2‖ :=
    funext fun a => Matrix.l2_opNorm_conjTranspose _
  unfold supIn
  dsimp only
  rw [e]

lemma holdIn_conj {ι : Type*} (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (f : ι → Fine → Mat)
    (P : ι → Fine → Prop) (X : Set Fine) :
    holdIn j (conjCfg U) β (fun i x => (f i x)ᴴ) P X = holdIn j U β f P X := by
  have e : holdTerm j (conjCfg U) β (fun i x => (f i x)ᴴ) = holdTerm j U β f := by
    funext a
    unfold holdTerm
    rw [conjCfg_eq, hol_conjC, Ad_conjU, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  unfold holdIn
  rw [e]

/-- **The size of the second entry in `𝔔^γ_v` is the same for `q̄`.** -/
lemma vxSize_conj (q : Cube S hM hR) (β : ℝ) (Φ : Quad S N) : vxSize q β Φ.conj = vxSize q β Φ := by
  unfold vxSize
  have hK := holdIn_conj (q.1 : ℕ) Φ.U β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9)) (enl q 9)
  have hψ := holdIn_conj (q.1 : ℕ) Φ.U β (fun _ : Unit => Φ.ψ) (siteIn (enl q 9)) (enl q 9)
  have sK := supIn_conj (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (plaqIn (enl q 9))
  have sψ := supIn_conj (fun _ : Unit => Φ.ψ) (siteIn (enl q 9))
  have sp := supIn_conj Φ.p (bondIn (enl q 9))
  simp only [Quad.conj] at hK hψ sK sψ sp ⊢
  rw [hK, hψ, sK, sψ, sp]

/-! ### The families -/

lemma QvT_conj {ccube γ β : ℝ} : ConjInvariant (QvT (hM := hM) (hR := hR) (N := N) G ccube γ β) := by
  intro q r Φ h
  unfold QvT at h ⊢
  split_ifs at h ⊢
  · exact ⟨QSmall_conj G h.1, by rw [vxSize_conj]; exact h.2⟩
  · trivial

lemma Qw_conj {cw : ℝ} : ConjInvariant (Qw (hM := hM) (hR := hR) (N := N) G cw) := by
  intro q r Φ h
  unfold Qw at h ⊢
  split_ifs at h ⊢
  · exact QSmall_conj G h
  · trivial

lemma Qu_conj {ccube : ℝ} : ConjInvariant (Qu (hM := hM) (hR := hR) (N := N) G ccube) := by
  intro q r Φ h
  unfold Qu at h ⊢
  split_ifs at h ⊢
  · exact QSmall_conj G h
  · trivial

lemma QY_conj {ccube cE : ℝ} {RX : ℕ} : ConjInvariant (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) := by
  intro q r Φ h
  unfold QY at h ⊢
  split_ifs at h ⊢
  · exact ⟨QSmall_conj G h.1, QSmall_conj G h.2⟩
  · exact QSmall_conj G h
  · trivial

lemma QXT_conj {ccube cE : ℝ} {RX : ℕ} {γ β : ℝ} :
    ConjInvariant (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) := fun q r Φ h =>
  ⟨QY_conj G q r Φ h.1, QvT_conj G q r Φ h.2⟩

lemma QGam_conj {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} :
    ConjInvariant (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) := by
  intro q r Φ h
  unfold QGam at h ⊢
  split_ifs at h ⊢
  · exact ⟨QY_conj G q 0 Φ h.1, QSmall_conj G h.2⟩
  · exact QY_conj G q r Φ h

lemma QGam'_conj {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' : ℝ} :
    ConjInvariant (QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam') := by
  intro q r Φ h
  unfold QGam' at h ⊢
  split_ifs at h ⊢
  · exact QSmall_conj G h
  · exact QGam_conj G q r Φ h

lemma QGamXT_conj {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' γ β : ℝ} :
    ConjInvariant (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) := fun q r Φ h =>
  ⟨QGam'_conj G q r Φ h.1, QvT_conj G q r Φ h.2⟩

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The conjugate of an admissible quadruple is admissible** for a conjugation invariant family. -/
lemma Admissible.conj {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔 : ConjInvariant 𝔔)
    {Y : Set Fine} {Φ : Quad S N} (h : Admissible hD RW 𝔔 Y Φ) : Admissible hD RW 𝔔 Y Φ.conj :=
  fun q r hq hr hsub => h𝔔 q r Φ (h q r hq hr hsub)

end WalkFamilies

end CoreLean
