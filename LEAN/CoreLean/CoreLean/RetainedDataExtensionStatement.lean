module

public import CoreLean.RetainedVariationalProblem
public import CoreLean.RetainedGaugeTruncation
public import CoreLean.RetainedChainTransport

@[expose] public section

/-! The data extension across one step of the retained domain sequence. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "logUnit" => fun W : GLN => LogM (W : Mat)

/-- The closed neighbourhood of a subset of the retained physical torus. -/
def dataExtensionNear (S : SeqDom) (E : Set Torus[S]) (r : ℝ) : Set Torus[S] :=
  {z | ∃ y ∈ E, dist z y ≤ r}

/-- The four-spacing neighbourhood of both sides of the removed layer boundary. -/
def dataExtensionBoundary (S : SeqDom) (m : ℕ) : Set Torus[S] :=
  dataExtensionNear S (S.Ω m) (4 * sp S.L S.k m) ∩
    dataExtensionNear S (S.Ω m)ᶜ (4 * sp S.L S.k m)

/-- The previous-level sites in the outer blocks chosen for axial normalisation. -/
def dataExtensionGaugeSites (S : SeqDom) (j : ℕ) : Set Fine[S] :=
  {x | S.ef x ∈ S.TL j ∧ ∃ y ∈ S.TL (j + 1), y ∉ S.Ω (j + 1) ∧
    y ∈ dataExtensionNear S (S.Ω (j + 1)) (3 * sp S.L S.k (j + 1)) ∧
    S.ef x ∈ S.Δy (j + 1, y)}

/-- The exact last-layer average evaluated from the extended lower data. -/
def dataExtensionAverage (S : SeqDom) (j : ℕ) (V : LBond (S.truncate j) → GLN)
    (c : LBond (S.truncate (j + 1))) : GLN :=
  Mcfg (hS S) S.mT S.k (fun _ => True) logUnit j (layerConfig (S.truncate j) V j)
    c.val.2.2 (crd S (j + 1) c.val.2.1)

/-- The data bound at plaquettes whose four physical corners are in `Z`. -/
def RegularDataOn (S : SeqDom) (Z : Set Torus[S]) (V : LBond S → GLN) (ε : ℝ) : Prop :=
  ∀ l i k x, IsDataPlaquette S l i k x →
    (∀ a b, levelPoint S l (dataCorner S l i k x a b) ∈ Z) →
    hs ((plaq (dataAtLevel S V l) i k x : Mat) - 1) ≤ ε

theorem regularDataOn_univ_iff (S : SeqDom) (V : LBond S → GLN) (ε : ℝ) :
    RegularDataOn S Set.univ V ε ↔ RegularData S V ε :=
  ⟨fun h l i k x hp => h l i k x hp (fun _ _ => Set.mem_univ _), fun h l i k x hp _ => h l i k x hp⟩

/-- The regular lower data, exterior plaquette covariance and quantitative
last-layer average in Lemma `lem:data-extension`. -/
def RetainedDataExtensionTheorem (G : GaugeGroup N) (L : ℕ) : Prop :=
  ∃ cEx Cax C3 : ℝ, 0 < cEx ∧ 0 < Cax ∧ 0 < C3 ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM → ∀ (j : ℕ), j < S.k →
    let upper := S.truncate (j + 1)
    let lower := S.truncate j
    ∀ (V : LBond upper → GLN), (∀ c, V c ∈ G.carrier) →
    ∀ (εOuter ε₁ : ℝ), 0 ≤ ε₁ → ε₁ ≤ min εOuter cEx → RegularData upper V εOuter →
    (∀ l i k x, IsDataPlaquette upper l i k x →
      (∃ a b, levelPoint S l (dataCorner upper l i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel upper V l) i k x : Mat) - 1) ≤ ε₁) →
    ∃ (u : Fine[S] → GLN) (W : LBond lower → GLN),
      (∀ x, u x ∈ G.carrier) ∧ (∀ c, W c ∈ G.carrier) ∧
      (∀ x, S.ef x ∈ S.TL (j + 1) → u x = 1) ∧
      (∀ x ∉ dataExtensionGaugeSites S j, u x = 1) ∧
      (∀ c : LBond upper, c.scale ≤ j →
        ∃ d : LBond lower, d.val = c.val ∧ W d = gaugeLayerData upper V u c) ∧
      (∀ c : LBond upper, c.scale < j → gaugeLayerData upper V u c = V c) ∧
      RegularData lower W (max εOuter ((1 + 4 * Cax * (L : ℝ)^2) * ε₁)) ∧
      (∀ l i k x, IsDataPlaquette lower l i k x →
        (∀ a b, levelPoint S l (dataCorner lower l i k x a b) ∉
          dataExtensionNear S (S.Ω (j + 1)) (2 * sp S.L S.k (j + 1))) →
        IsDataPlaquette upper l i k x ∧
        let uₓ := u (crd S 0 (levelPoint S l x))
        plaq (dataAtLevel lower W l) i k x =
          uₓ * plaq (dataAtLevel upper V l) i k x * uₓ⁻¹) ∧
      ∀ c : LBond upper, c.scale = j + 1 →
        ‖((dataExtensionAverage S j W c * (gaugeLayerData upper V u c)⁻¹ : GLN) : Mat) - 1‖ ≤
          4 * (L : ℝ) * C3 * Cax * (L : ℝ)^2 * ε₁

/-- The same data extension when the original and final plaquette bounds
are needed only on a support containing the top-layer plaquettes. -/
def RetainedDataExtensionOnTheorem (G : GaugeGroup N) (L : ℕ) : Prop :=
  ∃ cEx Cax C3 : ℝ, 0 < cEx ∧ 0 < Cax ∧ 0 < C3 ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM → ∀ (j : ℕ), j < S.k →
    let upper := S.truncate (j + 1)
    let lower := S.truncate j
    ∀ (Z : Set Torus[S]), (∀ i k x, IsDataPlaquette upper (j + 1) i k x →
      ∀ a b, levelPoint S (j + 1) (dataCorner upper (j + 1) i k x a b) ∈ Z) →
    ∀ (V : LBond upper → GLN), (∀ c, V c ∈ G.carrier) →
    ∀ (εOuter ε₁ : ℝ), 0 ≤ ε₁ → ε₁ ≤ min εOuter cEx → RegularDataOn upper Z V εOuter →
    (∀ l i k x, IsDataPlaquette upper l i k x →
      (∃ a b, levelPoint S l (dataCorner upper l i k x a b) ∈ dataExtensionBoundary S (j + 1)) →
      hs ((plaq (dataAtLevel upper V l) i k x : Mat) - 1) ≤ ε₁) →
    ∃ (u : Fine[S] → GLN) (W : LBond lower → GLN),
      (∀ x, u x ∈ G.carrier) ∧ (∀ c, W c ∈ G.carrier) ∧
      (∀ x, S.ef x ∈ S.TL (j + 1) → u x = 1) ∧
      (∀ x ∉ dataExtensionGaugeSites S j, u x = 1) ∧
      (∀ c : LBond upper, c.scale ≤ j →
        ∃ d : LBond lower, d.val = c.val ∧ W d = gaugeLayerData upper V u c) ∧
      (∀ c : LBond upper, c.scale < j → gaugeLayerData upper V u c = V c) ∧
      RegularDataOn lower Z W (max εOuter ((1 + 4 * Cax * (L : ℝ)^2) * ε₁)) ∧
      (∀ l i k x, IsDataPlaquette lower l i k x →
        (∀ a b, levelPoint S l (dataCorner lower l i k x a b) ∉
          dataExtensionNear S (S.Ω (j + 1)) (2 * sp S.L S.k (j + 1))) →
        IsDataPlaquette upper l i k x ∧
        let uₓ := u (crd S 0 (levelPoint S l x))
        plaq (dataAtLevel lower W l) i k x =
          uₓ * plaq (dataAtLevel upper V l) i k x * uₓ⁻¹) ∧
      ∀ c : LBond upper, c.scale = j + 1 →
        ‖((dataExtensionAverage S j W c * (gaugeLayerData upper V u c)⁻¹ : GLN) : Mat) - 1‖ ≤
          4 * (L : ℝ) * C3 * Cax * (L : ℝ)^2 * ε₁

end

end CoreLean.RetainedVariational
