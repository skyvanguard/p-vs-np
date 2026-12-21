-- CookLevinCapstone: objetivo parqueado de la hoja de ruta (notes/10,
-- paso 4): una maquina determinista que calcula encodeSym en tiempo
-- polinomico. Se enuncia aqui con su firma completa, como definicion
-- de Prop (no como sorry en un Solution), para que el resto de la
-- estructura pueda avanzar y referenciarlo mientras se construyen
-- los subobjetivos. Ver notes/07-registro-de-decisiones.md (entrada
-- 28) y notes/11-auditoria-modelos.md (ronda 19). Sin Mathlib.

import Formalization.CookLevinAlgebra
import Formalization.MachineTimeDefs
import Formalization.SolutionCookLevinSound

namespace PvsNP

/-- Objetivo parqueado: para cada maquina fuente Msrc y cada cota
    Tbound polinomica (la hipotesis de NP_Language), existe una
    maquina determinista Menc que escribe
    encodeSym Msrc input (Tbound input.length) en a lo sumo
    t 0 input.length pasos, con t polinomica. El cabezal final h y
    la longitud exacta lb son existenciales: el enunciado no fija
    la cinta de trabajo intermedia, solo la transformacion de
    entrada a salida. La forma universal en Msrc y Tbound es la
    necesaria para el corolario de pago: np_language_iff_sat
    entrega una M y un Tbound concretos. -/
def EncodeComputesGoal : Prop :=
  ∀ (Msrc : Machine) (Tbound : Nat → Nat), PolyTimeBound Tbound →
    ∃ (Menc : Machine) (h lb t : Nat → Nat → Nat),
      Menc.Valid ∧ Deterministic Menc ∧ PolyTimeBound (fun n => t 0 n) ∧
        ComputesInSteps (fun _ => True) Menc
          (fun _ input => encodeSym Msrc input (Tbound input.length))
          h lb t

/-- Lo que el objetivo parqueado entregaria de inmediato: una
    cota polinomica de pasos desde cabezal 0 para la maquina que
    calcula encodeSym. -/
theorem EncodeComputesGoal_imp_polyTimeBound (hgoal : EncodeComputesGoal)
    (Msrc : Machine) (Tbound : Nat → Nat) (hT : PolyTimeBound Tbound) :
    ∃ t : Nat → Nat → Nat, PolyTimeBound (fun n => t 0 n) := by
  obtain ⟨_Menc, _h, _lb, t, _hv, _hd, ht, _hspec⟩ := hgoal Msrc Tbound hT
  exact ⟨t, ht⟩

/-- Corolario de pago (condicional): si EncodeComputesGoal vale,
    todo lenguaje NP (en el modelo de SoundCookLevinDefs) se reduce
    a SAT por una maquina determinista polinomica: la entrada se
    codifica con encodeSym (computado por Menc en tiempo
    polinomico) y la pertenencia a L equivale a la satisfacibilidad
    de la decodificacion de esa cadena. La equivalencia usa
    np_language_iff_sat (completitud + sonoridad de
    encode_sat_iff_acceptingTrace) y decodeClauses_encodeSym
    (fidelidad de la serializacion). -/
theorem EncodeComputesGoal_imp_reduction {L : List Symbol → Prop}
    (hgoal : EncodeComputesGoal) (hL : NP_Language L) :
    ∃ (M : Machine) (Tbound : Nat → Nat) (Menc : Machine)
      (h lb t : Nat → Nat → Nat),
      Menc.Valid ∧ Deterministic Menc ∧ PolyTimeBound Tbound ∧
        PolyTimeBound (fun n => t 0 n) ∧
        ComputesInSteps (fun _ => True) Menc
          (fun _ input => encodeSym M input (Tbound input.length))
          h lb t ∧
        ∀ input, (∀ s ∈ input, s ∈ M.symbols) →
          (L input ↔ Satisfiable
            (decodeClauses (encodeSym M input (Tbound input.length)))) := by
  obtain ⟨M, Tbound, hM, hk, hLacc⟩ := hL
  obtain ⟨Menc, h, lb, t, hv, hd, ht, hspec⟩ := hgoal M Tbound hk
  refine ⟨M, Tbound, Menc, h, lb, t, hv, hd, hk, ht, hspec, fun input hinput => ?_⟩
  have hsat := (hLacc input hinput).trans
    (encode_sat_iff_acceptingTrace hM hinput).symm
  rw [hsat, decodeClauses_encodeSym]

/- Subobjetivos pendientes para cerrar EncodeComputesGoal:
    1. Cota polinomica del numero total de literales de encode
       (encodeSym_length lo reduce a la suma de longitudes de
       clausulas mas una por clausula por el separador 0;
       encode_length_le_pow acota solo el numero de clausulas).
       Pendiente de analisis por familia.
    2. Contadores de indices stateVar / headVar / symVar sobre la
       cinta (aritmetica de offsets en unary/binary).
    3. Generacion de exactlyOne sobre listas de variables.
    4. Filtro hasTransitionB en transitionClauses (decidible por
       checkTransition_decides, con su coste Tm explicito).
    5. Composicion de las 8 familias con ComputesInSteps.compose,
       colapsando la cota con ComputesInSteps.compose_polyTimeBound2
       y los lemas PolyTimeBoundC de MachineTimeDefs.
    La interfaz ComputesInSteps (CookLevinAlgebra) y las instancias
    de writeListMachine, appendMachine y scanRightMachine ya estan
    probadas; checkTransitionMachine esta empaquetada como decisor
    (checkTransition_decides) y la fidelidad de encodeSym esta
    probada (decodeClauses_encodeSym). -/

end PvsNP
