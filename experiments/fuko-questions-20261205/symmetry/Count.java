import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.Module;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.A4Solution;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;

// 使い方: java -cp alloy.jar:. Count likes.als <symmetry>
public class Count {
    public static void main(String[] args) throws Exception {
        A4Reporter rep = new A4Reporter();
        Module world = CompUtil.parseEverything_fromFile(rep, null, args[0]);
        A4Options opt = new A4Options();
        opt.symmetry = Integer.parseInt(args[1]);
        Command cmd = world.getAllCommands().get(0);
        A4Solution sol = TranslateAlloyToKodkod.execute_command(rep, world.getAllReachableSigs(), cmd, opt);
        int n = 0;
        while (sol.satisfiable()) { n++; sol = sol.next(); }
        System.out.println("symmetry=" + args[1] + " solutions=" + n);
    }
}
