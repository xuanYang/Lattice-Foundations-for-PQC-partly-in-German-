import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Öffne Namespaces, um Schreibarbeit zu sparen
open BigOperators
open Submodule

-- Wir definieren unseren Arbeitsraum V als einen reellen Skalarproduktraum.
-- Das gibt uns automatisch Vektoraddition, Skalarmultiplikation, innere Produkte und eine Norm (‖v‖).
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Ein Gitter (Lattice) wird durch eine Basis von Vektoren erzeugt.
    Wir definieren es hier als eine Struktur, die eine endliche Anzahl
    linear unabhängiger Vektoren enthält. -/
structure Lattice (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  -- Die Dimension / Anzahl der Basisvektoren
  n : ℕ
  -- Die Basisvektoren als indizierte Familie (Fin n ist die Menge {0, 1, ..., n-1})
  basis_vectors : Fin n → V
  -- Der Beweis, dass diese Vektoren über ℝ linear unabhängig sind
  indep : LinearIndependent ℝ basis_vectors

/-- Der ℤ-Spann der Basisvektoren generiert die eigentlichen Gitterpunkte. -/
def latticePoints (L : Lattice V) : Submodule ℤ V :=
  span ℤ (Set.range L.basis_vectors)

/-- Ein simples erstes Lemma: 
    Der Nullvektor gehört immer zu den generierten Gitterpunkten. -/
lemma zero_in_lattice (L : Lattice V) : (0 : V) ∈ latticePoints L := by
  -- Submodule in Lean enthalten per Definition immer das Nullelement.
  -- Daher reicht ein einziger Taktik-Aufruf.
  exact Submodule.zero_mem (latticePoints L)

/-- Die Norm eines Vektors (wie in PQC für Shortest Vector Problem benötigt).
    Wir greifen direkt auf die ‖v‖ Notation von mathlib zurück. -/
def vector_norm (v : V) : ℝ := ‖v‖

/-- Lemma: Die Norm ist immer positiv oder null. -/
lemma norm_pos_or_zero (v : V) : 0 ≤ vector_norm v := by
  -- mathlib hat genau dieses Lemma bereits unter dem Namen 'norm_nonneg' gespeichert.
  exact norm_nonneg v
