module

public import CoreLean.WilsonLoop.Core.StepParts
public import CoreLean.WilsonLoop.Lattice.ConfigCast

@[expose] public section

/-!
# The transport of parts along an equality of the numbers of sites

The families of a density live over the lattice with `M^{…}` sites of the cube system, and the systems of a step over the lattice of its sequence of domains. The two numbers
of sites are equal, and a number which has a part over the one has a part over the other.

* `BdArgs.cast`: the arguments over the other lattice.
* `HasPart.of_cast`: the transport.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N m n j : ℕ} [NeZero m] [NeZero n]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

theorem mem_bondsIn_cast (e : m = n) {Y : Finset (Site m)} {Y' : Finset (Site n)} (hY : Y' = Y.image (Site.cast e)) (b : bondsIn Y') :
    ((b.1.1, b.1.2.cast e.symm) : Fin 4 × Site m) ∈ bondsIn Y := by
  subst e
  have h1 : Y' = Y := hY.trans Finset.image_id
  subst h1
  exact b.2

/-- **The arguments of a boundary term over the other lattice.** -/
def BdArgs.cast (e : m = n) {Y : Finset (Site m)} {Y' : Finset (Site n)} (hY : Y' = Y.image (Site.cast e)) (t : BdArgs N m j Y) : BdArgs N n j Y' :=
  (⟨fun b => t.1.U ⟨_, mem_bondsIn_cast e hY b⟩, fun b => t.1.J ⟨_, mem_bondsIn_cast e hY b⟩⟩, fun x => t.2.1 (x.cast e.symm), fun i => Form1.cast e (t.2.2 i))

/-- The arguments of a gauge field with its current are transported to those of the transported gauge field. -/
theorem BdArgs.cast_ofCurrent (e : m = n) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) {Y : Finset (Site m)} {Y' : Finset (Site n)} (hY : Y' = Y.image (Site.cast e))
    (U : Config N m) (h : Fin j → Form1 N m) :
    BdArgs.cast e hY ((PairOn.ofCurrent a hG Y U, 1, h) : BdArgs N m j Y) = (PairOn.ofCurrent a hG Y' (Config.cast e U), 1, fun i => Form1.cast e (h i)) := by
  subst e
  have h1 : Y' = Y := hY.trans Finset.image_id
  subst h1
  rfl

/-- **The transport of a part.** -/
theorem HasPart.of_cast (e : m = n) {G : GaugeGroup N} {P : Type*} {Y W A : Finset (Site m)} {Y' W' A' : Finset (Site n)} (hY : Y' = Y.image (Site.cast e))
    (hW : W' = W.image (Site.cast e)) (hA : A' = A.image (Site.cast e)) {Rb : Fin j → Set (Fin 4 × Site m)} {Rb' : Fin j → Set (Fin 4 × Site n)}
    (hRb : ∀ i μ x, (μ, x.cast e) ∈ Rb' i ↔ (μ, x) ∈ Rb i) {𝒜 : ScaleForms N m → P → Set (BdArgs N m j Y)} {𝒜' : ScaleForms N n → P → Set (BdArgs N n j Y')}
    (h𝒜 : ∀ F p, ∀ t ∈ 𝒜 F p, BdArgs.cast e hY t ∈ 𝒜' (fun l => Form1.cast e (F l)) p) {Ω : Type*} {F : Ω → ScaleForms N m} {p : Ω → P} {t : Ω → BdArgs N m j Y}
    {free : Prop} {z : Ω → ℂ} {b : ℝ}
    (H : HasPart G W' Rb' A' 𝒜' (fun ω l => Form1.cast e (F ω l)) p (fun ω => BdArgs.cast e hY (t ω)) free z b) : HasPart G W Rb A 𝒜 F p t free z b := by
  subst e
  obtain rfl : Y' = Y := hY.trans Finset.image_id
  obtain rfl : W' = W := hW.trans Finset.image_id
  obtain rfl : A' = A := hA.trans Finset.image_id
  obtain rfl : Rb' = Rb := funext fun i => Set.ext fun b => hRb i b.1 b.2
  obtain ⟨Dat, val, h1, h2, h3, h4⟩ := H
  exact ⟨Dat, val, h1, fun F p t ht => h2 _ _ (h𝒜 F p t ht), h3, h4⟩

end CoreLean.WilsonLoop

end
