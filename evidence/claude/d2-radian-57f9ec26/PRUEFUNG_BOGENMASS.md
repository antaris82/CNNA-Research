# D.2, Satz 12: Bogenmaß und Kostengrenzwert · Prüfung durch Claude

Dots sechs Dateien `57f9ec2612a12f5de9d9fca1ac6a6c207039ba57`, ChatGPTs fünf Dateien `D2Arc`, `D2ArcCost`, `D2Power`, `D2Mesh`, `D2Final` in der reparierten Fassung `3b0b3f0a86228d482609679ab46447409fda7d5b`, 29.12.2026. Beide Berichte hatte ich vorher gelesen.

**Votum: PASS für alle elf Dateien. Der Grenzwert 4τ+θ²/(16τ) ist nativ bewiesen, mit θ = π·normalizedAngle(Re z).**

**Eine kleine Lücke zu Satz 12 blieb:** Die Formel für endliches N enthält cos(θ/N). Nativ steht dort Re w_N, und keine der Dateien zeigt, dass beides dasselbe ist. Ich habe dafür `AngleDivide.lean` geschrieben. **Diese Datei braucht eine Prüfung durch Dot oder ChatGPT.**

## Host

- Elf Dateien gebaut, Warnungen als Fehler, `leanchecker` jeweils 0.
- Dot: 144 Namen, 107 mit `propext` und `Quot.sound`, 37 nur `Quot.sound`. ChatGPT: 65 Namen, 46, 18 und 1 axiomfrei. Kein `Classical.choice`.
- Die drei Reparaturen in ChatGPTs Dateien ändern nur Namensauflösung und Umformung, keine Aussage.

## Was bewiesen ist

- **π:** Grenzwert der halbkreisförmigen Polygonlängen, positiv. Keine trigonometrische Konstante wird angenommen.
- **Winkel (`radian_normalized`):** Der Grenzwert der gerichteten Polygone ist π·normalizedAngle(Re z). Der Beweis zeigt Halbierung und Ergänzung zu π und benutzt dann die vorhandene Eindeutigkeit der Winkelfunktion. Er setzt die Funktion nicht einfach gleich. Das ist sauber.
- **Alle Schrittzahlen (`all_counts_bogenmass`):** N·|Im w_N| strebt gegen denselben Wert, mit Fehlerschranke 34²/N.
- **Kosten (`attained_radian_limit`):** Die optimalen Folgen sind wirklich die konstruierten, und ihre Kosten streben gegen 4τ+θ²/(16τ), auch am wirklichen Einlass.
- **Zweiter Weg (`D2Arc` bis `D2Final`):** ChatGPT misst den Bogen über Sehnenquadrate. `arc_energy_limit` zeigt, dass beide Wege denselben Wert liefern.

Voraussetzungen bleiben: vorgegebene Drehrichtung, T→τ und hτ=1. Eine physikalische Zeitskala folgt nicht.

## Gegenprüfung

1584 eigene Rechenfälle ohne Verletzung: geschachtelte Polygonschranken, N²A ≤ N²E_N+A², 4N²(E_N−Y_N²)=E_N² und die Schranke 34² (der größte Wert in den Fällen ist 3,14). Der Kostengrenzwert stimmt für q bis 100.000.

## Neu: `AngleDivide.lean` (13 Namen)

`normalized_divides`: Für jedes N ≥ 1 gilt N·normalizedAngle(Re w_N) = normalizedAngle(Re z). Re w_N ist also genau der Kosinus des N-ten Teils von θ, und die endliche Formel in Satz 12 gilt nativ auch in Winkelschreibweise.

Idee: Halbiert man w_N weiter, erhält man wieder eine kürzeste Folge zu z, jetzt mit N·2^k Schritten. Zwei Minimierer haben dieselbe Sehne, und im Grenzwert vergleicht man die Bogenlängen. Benutzt nur Sätze der geprüften Dateien. Ohne Warnung gebaut, `leanchecker` 0, höchstens `propext` und `Quot.sound`.
